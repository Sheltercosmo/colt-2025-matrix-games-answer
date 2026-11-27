import MatrixGames.EquilibriumCertificates.OrderedRingFeasibility

/-! Rational bisection for a threshold, allowing distinct additive errors on each side. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing

/-- Each true answer moves the upper endpoint; a false answer moves the lower endpoint. -/
def bisect (test : ℚ→Bool) : ℕ → ℚ×ℚ → ℚ×ℚ
  | 0,z => z
  | n+1,(l,u) =>
      let mid := (l+u)/2
      if test mid then bisect test n (l,mid) else bisect test n (mid,u)

theorem bisect_width (test : ℚ→Bool) (k : ℕ) (l u : ℚ) :
    (bisect test k (l,u)).2-(bisect test k (l,u)).1=(u-l)/2^k := by
  induction k generalizing l u with
  | zero => simp [bisect]
  | succ k ih => simp only [bisect]; split <;> rw [ih,pow_succ] <;> ring

theorem bisect_inside (test : ℚ→Bool) (k : ℕ) {l u : ℚ} (h : l≤u) :
    l≤(bisect test k (l,u)).1 ∧ (bisect test k (l,u)).1≤(bisect test k (l,u)).2 ∧
      (bisect test k (l,u)).2≤u := by
  induction k generalizing l u with
  | zero => exact ⟨le_rfl,h,le_rfl⟩
  | succ k ih =>
    have low : l≤(l+u)/2 := by linarith
    have high : (l+u)/2≤u := by linarith
    simp only [bisect]; split
    · obtain ⟨x,y,z⟩ := ih low; exact ⟨x,y,z.trans high⟩
    · obtain ⟨x,y,z⟩ := ih high; exact ⟨low.trans x,y,z⟩

/-- Bracketing requires only the two one-sided implications at a tested cost.
In particular the optimum need not be attained, even at a queried threshold. -/
theorem bisect_encloses (test : ℚ→Bool) (k : ℕ) {v : ℝ} {l u : ℚ}
    (bounds : (l:ℝ)≤v ∧ v≤(u:ℝ))
    (yes : ∀ q : ℚ, l≤q → q≤u → test q=true → v≤(q:ℝ))
    (no : ∀ q : ℚ, l≤q → q≤u → test q=false → (q:ℝ)≤v) :
    ((bisect test k (l,u)).1:ℝ)≤v ∧ v≤((bisect test k (l,u)).2:ℝ) := by
  induction k generalizing l u with
  | zero => exact bounds
  | succ k ih =>
    have order : l≤u := by exact_mod_cast bounds.1.trans bounds.2
    have low : l≤(l+u)/2 := by linarith
    have high : (l+u)/2≤u := by linarith
    simp only [bisect]
    split <;> rename_i z
    · exact ih ⟨bounds.1,yes _ low high z⟩ (fun q h1 h2 => yes q h1 (h2.trans high))
        (fun q h1 h2 => no q h1 (h2.trans high))
    · exact ih ⟨no _ low high (Bool.eq_false_iff.mpr z),bounds.2⟩
        (fun q h1 h2 => yes q (low.trans h1) h2) (fun q h1 h2 => no q (low.trans h1) h2)

/-- A certified bracket for the finite optimum yields a bracket for the original
problem with explicitly transferred errors, including its exact reported width. -/
theorem bisect_transfer (test : ℚ→Bool) (k : ℕ) {v t left right : ℝ} {l u : ℚ}
    (bounds : (l:ℝ)≤v ∧ v≤(u:ℝ))
    (yes : ∀ q : ℚ, l≤q → q≤u → test q=true → v≤(q:ℝ))
    (no : ∀ q : ℚ, l≤q → q≤u → test q=false → (q:ℝ)≤v)
    (rel : v-left≤t ∧ t≤v+right) :
    let out := bisect test k (l,u)
    (out.1:ℝ)-left≤t ∧ t≤(out.2:ℝ)+right ∧
      ((out.2:ℝ)+right)-((out.1:ℝ)-left)=((u:ℝ)-l)/2^k+left+right := by
  dsimp only
  have cert := bisect_encloses test k bounds yes no
  have wid : ((bisect test k (l,u)).2:ℝ)-((bisect test k (l,u)).1:ℝ)=((u:ℝ)-l)/2^k := by
    exact_mod_cast bisect_width test k l u
  exact ⟨by linarith [cert.1,rel.1],by linarith [cert.2,rel.2],by linarith⟩

/-- A rational-only choice of a sufficient number of bisection rounds. -/
def roundsFor (l u error : ℚ) := Nat.clog 2 ⌈(u-l)/error⌉₊

theorem width_at_rounds (l u : ℚ) {error : ℚ} (hp : 0<error) :
    (u-l)/2^(roundsFor l u error)≤error := by
  have high : ⌈(u-l)/error⌉₊ ≤ 2^roundsFor l u error := Nat.le_pow_clog (by decide) _
  have bound := (Nat.le_ceil ((u-l)/error)).trans (show (⌈(u-l)/error⌉₊:ℚ)≤2^roundsFor l u error by exact_mod_cast high)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [(div_le_iff₀ hp).mp bound]

end GameUniqueness.EquilibriumCertificates.OrderedRing
