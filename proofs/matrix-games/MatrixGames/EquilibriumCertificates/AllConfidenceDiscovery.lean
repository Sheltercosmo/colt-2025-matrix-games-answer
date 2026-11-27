import MatrixGames.EquilibriumCertificates.LabeledSearchFamily
import MatrixGames.EquilibriumCertificates.RectangularDiscoveryLower

/-! # The rectangular price of discovery at every confidence level

Named certificates can be randomly thinned at small success probabilities.
On the labeled search family every common learning rule pays that same
success factor times the number of ordinary hidden locations.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m r k : ℕ}

private def immediate [NeZero n] [NeZero m] : Rule n m where
  cell _ _ := (0,0)
  halt _ _ := true
  advice _ _ := (0,0)
  cell_m _ := measurable_const
  halt_m _ := measurable_const
  advice_m _ := measurable_const

theorem pointwise_at_one [NeZero n] [NeZero m] (A : Board n m) (c : ℝ≥0) (ε : ℝ) :
    pointwise A c ε 1=0 := by
  apply le_antisymm _ (zero_le _)
  have ok : globallyCorrect (immediate (n:=n) (m:=m)) c ε 1 := by
    intro B E
    refine ⟨Filter.Eventually.of_forall fun _ => ⟨0,rfl⟩,?_⟩
    simpa using (measure_mono (μ:=law E) (subset_univ (error immediate B ε)))
  apply pointwise_le ok
  intro E
  have zero (ω : Tape n m) : count immediate ω=0 := by
    simpa using count_eq_firstStop immediate ω (T:=0) ⟨rfl,fun j => Fin.elim0 j⟩
  simp [expected,zero]

/-- Randomly entering the named procedure obtains the exact linear success
factor, with termination and correctness on every admissible board. -/
theorem thin_named [NeZero n] [NeZero m] (A : Board n m) (c : ℝ≥0) (ε : ℝ) {δ : ℝ}
    (hd : 1/10<δ) (hd' : δ<1) :
    pointwise A c ε δ ≤ ENNReal.ofReal (10*(1-δ)/9)*pointwise A c ε (1/10) := by
  let w := 10*(1-δ)/9
  have wp : 0<w := by dsimp [w]; linarith
  have one : w<1 := by dsimp [w]; linarith
  have h := pointwise_interpolate A c ε (α:=1/10) (β:=1) (by norm_num) (by norm_num) wp one
  rw [pointwise_at_one,mul_zero,add_zero,show w*(1/10)+(1-w)*1=δ by dsimp [w]; ring] at h
  exact h

/-- A smaller success target thins the named run. The common procedure
still spends a constant fraction of the matrix size times this target. -/
theorem weak_separation {P : Rule (r+1) (m+1)} {c : ℝ≥0} {ε δ : ℝ}
    (hcorr : globallyCorrect P c ε δ) (hr : 2≤r) (hm : 2≤m) (hc : 0<c)
    (he : 0<ε) (hd : 1/10<δ) (hd' : δ<1) :
    ∃ A : Board (r+1) (m+1),
      ENNReal.ofReal ((1-δ)*(r-1:ℕ)*(m/2:ℕ)/16) ≤ expected P (noiseless A c) ∧
      pointwise A c ε δ ≤ ENNReal.ofReal (92160*(1-δ)*((r:ℝ)+m+2)) := by
  let α := 1-δ
  have ap : 0<α := sub_pos.mpr hd'
  let J := ⌈2/α⌉₊
  have many : 2≤(J:ℝ)*α := (div_le_iff₀ ap).mp (Nat.le_ceil _)
  have jp : 0<J := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨F,named⟩ := Labeled.family (r:=r) (Labeled.consecutive m) hc he jp
  obtain ⟨M,i,l,cost⟩ := weak_planted_cost hcorr F hr (by omega) (by linarith) hd' many
  refine ⟨_,cost,(thin_named (F.board M i l) c ε hd hd').trans ?_⟩
  apply (mul_le_mul_left' (named M i l) _).trans_eq
  rw [←ENNReal.ofReal_mul (by positivity : 0≤10*(1-δ)/9)]
  congr 1; ring

private theorem weak_dimension {r m : ℕ} (hr : 3≤r) (hm : 3≤m) {α : ℝ} (ha : 0<α) :
    (((min (r+1) (m+1):ℕ):ℝ)/200000000)*(92160*α*((r:ℝ)+m+2)) ≤ α*(r-1:ℕ)*(m/2:ℕ)/16 := by
  let s := min (r+1) (m+1)
  have h₁ : (s:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast min_le_left (r+1) (m+1)
  have h₂ : (s:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast min_le_right (r+1) (m+1)
  have nr : (r:ℝ)+1 ≤ 2*(r-1:ℕ) := by exact_mod_cast (show r+1≤2*(r-1) by omega)
  have mc : (m:ℝ)+1 ≤ 4*(m/2:ℕ) := by exact_mod_cast (show m+1≤4*(m/2) by omega)
  have s1 := mul_le_mul_of_nonneg_right h₁ (by positivity : 0≤(m:ℝ)+1)
  have s2 := mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤(r:ℝ)+1)
  have both := mul_le_mul nr mc (by positivity : 0≤(m:ℝ)+1) (by positivity)
  have per : (s:ℝ)*((r:ℝ)+m+2) ≤ 16*(r-1:ℕ)*(m/2:ℕ) := by nlinarith only [s1,s2,both]
  have all := mul_le_mul_of_nonneg_left per ha.le
  change (s:ℝ)/200000000*(92160*α*((r:ℝ)+m+2)) ≤ _
  have zz : 0≤α*(r-1:ℕ)*(m/2:ℕ) := by positivity
  nlinarith only [all,zz]

/-- Every globally valid learner pays a worst-case competitive ratio
proportional to the shorter side, at every confidence between zero and one. -/
theorem competitive_discovery_all_confidences (hn : 2≤n) (hm : 2≤m) {c : ℝ≥0} {ε δ : ℝ}
    (hc : 0<c) (he : 0<ε) (hd : 0<δ) (hd' : δ<1) :
    ENNReal.ofReal ((min n m : ℕ)/200000000 : ℝ) ≤ competitive n m c ε δ := by
  by_cases small : δ≤1/10
  · exact competitive_discovery_lower hn hm hc he hd small
  by_cases thin : min n m≤3
  · apply le_trans _ (one_le_competitive hn hm hc he hd hd')
    rw [←ENNReal.ofReal_one]
    have smallSide : ((min n m:ℕ):ℝ)≤3 := by exact_mod_cast thin
    exact ENNReal.ofReal_le_ofReal (by linarith)
  cases n with
  | zero => omega
  | succ r =>
    cases m with
    | zero => omega
    | succ k =>
      have hr : 3≤r := by omega
      have hk : 3≤k := by omega
      apply le_iInf
      intro P
      obtain ⟨A,hard,easy⟩ := weak_separation P.2 (by omega : 2≤r) (by omega : 2≤k)
        hc he (lt_of_not_ge small) hd'
      apply le_trans _ (named_ratio_le P.1 A c ε δ)
      have ap := sub_pos.mpr hd'
      have rp : 0<((r-1:ℕ):ℝ) := by exact_mod_cast (show 0<r-1 by omega)
      have kp : 0<((k/2:ℕ):ℝ) := by exact_mod_cast (show 0<k/2 by omega)
      have pf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top easy
      have hp := (ENNReal.ofReal_pos.mpr (by positivity : 0<(1-δ)*(r-1:ℕ)*(k/2:ℕ)/16)).trans_le
        (hard.trans (le_iSup _ (noiseless A c)))
      apply (ENNReal.le_div_iff_mul_le (Or.inr hp.ne') (Or.inl pf)).mpr
      apply (mul_le_mul_left' easy _).trans
      rw [←ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (weak_dimension hr hk ap)).trans
        (hard.trans (le_iSup _ (noiseless A c)))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

