import MatrixGames.EquilibriumCertificates.WeightedBlockContrast

/-! # Integer allocations for a signed observation block

A cell of coefficient `aᵢ` receives a number of observations proportional
to `|aᵢ|`, rounded upward. Zero coefficients cost no queries. The resulting
block on the actual cell tape implements the original contrast. -/

namespace GameUniqueness.EquilibriumCertificates.BlockContrast
open AdaptiveExperiment
open scoped BigOperators NNReal
noncomputable section
variable {I : Type*} [Fintype I]

def totalWeight (a : I → ℝ) := ∑ i, |a i|

def copies (a : I → ℝ) (t : ℝ) (i : I) : ℕ := ⌈t*|a i|/totalWeight a⌉₊

theorem rounded_cost (a : I → ℝ) {t : ℝ} (ht : 0 < t) (h : 0 < totalWeight a) :
    (∑ i, (copies a t i : ℝ)) ≤ t + ((Finset.univ.filter (fun i => a i ≠ 0)).card : ℝ) := by
  classical
  have bound (i : I) : (copies a t i : ℝ) ≤ t*|a i|/totalWeight a + if a i ≠ 0 then 1 else 0 := by
    by_cases hi : a i = 0
    · simp [copies,hi]
    · simpa [copies,hi] using (Nat.ceil_lt_add_one
        (div_nonneg (mul_nonneg ht.le (abs_nonneg _)) h.le : 0 ≤ t*|a i|/totalWeight a)).le
  refine (Finset.sum_le_sum fun i _ => bound i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  change t * totalWeight a / totalWeight a + _ = _
  rw [mul_div_cancel_right₀ t h.ne', Finset.sum_boole]

theorem copies_positive (a : I → ℝ) {t : ℝ} (ht : 0 < t) (h : 0 < totalWeight a)
    {i : I} (hi : a i ≠ 0) : 0 < copies a t i :=
  Nat.ceil_pos.mpr (div_pos (mul_pos ht (abs_pos.mpr hi)) h)

theorem rounded_variance (a : I → ℝ) {t : ℝ} (ht : 0 < t) (h : 0 < totalWeight a) :
    (∑ i, (a i)^2 / copies a t i) ≤ (totalWeight a)^2/t := by
  have bound (i : I) : (a i)^2 / copies a t i ≤ |a i| * totalWeight a / t := by
    by_cases hi : a i = 0
    · simp [hi]
    · have hp : (0:ℝ) < copies a t i := Nat.cast_pos.mpr (copies_positive a ht h hi)
      have C := (div_le_iff₀ h).mp (Nat.le_ceil (t*|a i|/totalWeight a))
      have H := mul_le_mul_of_nonneg_left C (abs_nonneg (a i))
      apply (div_le_div_iff₀ hp ht).mpr
      rw [← sq_abs (a i)]
      unfold copies
      nlinarith
  refine (Finset.sum_le_sum fun i _ => bound i).trans_eq ?_
  rw [← Finset.sum_div, ← Finset.sum_mul, sq]
  rfl

variable {n m : ℕ}
abbrev Slot (a : Cell n m → ℝ) (t : ℝ) := Σ i, Fin (copies a t i)

def roundedDesign (a : Cell n m → ℝ) (t : ℝ) : Design n m (Fintype.card (Slot a t)) where
  cell u := ((Fintype.equivFin (Slot a t)).symm u).1
  weight u := let i := ((Fintype.equivFin (Slot a t)).symm u).1
              a i / (copies a t i : ℝ)

theorem rounded_target (a : Cell n m → ℝ) {t : ℝ} (ht : 0 < t) (ha : 0 < totalWeight a)
    (B : Fin n → Fin m → ℝ) :
    target (roundedDesign a t) B = ∑ i : Cell n m, a i * B i.1 i.2 := by
  unfold target
  rw [← Equiv.sum_comp (Fintype.equivFin (Slot a t))]
  simp only [roundedDesign, Equiv.symm_apply_apply, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  · have hp : (copies a t i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (copies_positive a ht ha hi)).ne'
    field_simp [hp]

theorem rounded_query_count (a : Cell n m → ℝ) {t : ℝ} (ht : 0 < t) (ha : 0 < totalWeight a) :
    (Fintype.card (Slot a t) : ℝ) ≤ t + ((Finset.univ.filter (fun i => a i ≠ 0)).card : ℝ) := by
  simpa only [Slot, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum] using rounded_cost a ht ha

theorem rounded_proxy (a : Cell n m → ℝ) {t : ℝ} (ht : 0 < t) (ha : 0 < totalWeight a)
    (c : ℝ≥0) : (proxy (roundedDesign a t) c : ℝ) ≤ c * (totalWeight a)^2 / t := by
  change (↑(∑ u, _ : ℝ≥0) : ℝ) ≤ _
  push_cast
  rw [← Equiv.sum_comp (Fintype.equivFin (Slot a t))]
  simp only [roundedDesign, Equiv.symm_apply_apply]
  change (∑ s : Slot a t, (a s.1 / copies a t s.1)^2 * (c:ℝ)) ≤ _
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = ∑ i, ((a i)^2 / copies a t i) * c := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · have hp : (copies a t i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (copies_positive a ht ha hi)).ne'
        field_simp [hp]
        ring
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ ((totalWeight a)^2/t) * (c:ℝ) := mul_le_mul_of_nonneg_right (rounded_variance a ht ha) c.2
        _ = _ := by ring

end
end GameUniqueness.EquilibriumCertificates.BlockContrast
