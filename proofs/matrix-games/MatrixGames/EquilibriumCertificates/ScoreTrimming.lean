import MatrixGames.EquilibriumCertificates.SupportEnvelope
import MatrixGames.EquilibriumCertificates.PosteriorInvalidation

/-! # Removing well-observed deviations from a single adaptive record -/

open scoped BigOperators
namespace GameUniqueness.EquilibriumCertificates
noncomputable section
variable {R C : Type*} [Fintype R] [Fintype C]

/-- A probability vector contains at most one coordinate strictly above one half. -/
theorem heavy_unique {p : R → ℝ} (hp : IsStrategy p) {i j : R}
    (hi : 1/2 < p i) (hj : 1/2 < p j) : i = j := by
  classical
  by_contra hn
  have h : ∑ b ∈ ({i,j}:Finset R), p b ≤ ∑ b, p b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hp.1 b)
  simp [hn,hp.2] at h
  linarith

/-- Every finite set of heavy coordinates has cardinality at most one. -/
theorem heavy_card_le_one {p : R → ℝ} (hp : IsStrategy p) (J : Finset R)
    (hJ : ∀ i ∈ J, 1/2 < p i) : J.card ≤ 1 :=
  Finset.card_le_one.mpr fun i hi j hj => heavy_unique hp (hJ i hi) (hJ j hj)

/-- Counts and score sums can be those of an adaptive record including its
independent baseline-estimation observations. Only the displayed record
inequalities enter, so the selected set and the weights may depend on it. -/
theorem trim_inverse_square_mass {p : R → ℝ} (hp : IsStrategy p)
    (I : Finset R) (d N Z : R → ℝ) {r t : ℝ} (hr : 0<r) (ht : 0<t)
    (hd : ∀ i∈I, r ≤ d i) (hN : ∀ i, 0 ≤ N i) :
    (∑ i ∈ I, 1/(d i)^2) ≤
      (∑ i ∈ I.filter (fun i => p i ≤ 1/2 ∧ N i*(d i)^2 ≤ t ∧ |Z i| * d i ≤ t), 1/(d i)^2)
      + 1/r^2 + (∑ i, N i)/t + (∑ i, (Z i)^2)/t^2 := by
  classical
  let keep i := p i ≤ 1/2 ∧ N i*(d i)^2 ≤ t ∧ |Z i| * d i ≤ t
  have one i (hi : i∈I) :
      1/(d i)^2 ≤ (if keep i then 1/(d i)^2 else 0) +
        (if 1/2 < p i then 1/r^2 else 0) + N i/t + (Z i)^2/t^2 := by
    have hdi : 0 < d i := hr.trans_le (hd i hi)
    have hd2 : 0 < (d i)^2 := sq_pos_of_pos hdi
    have rn : 0 ≤ N i/t := div_nonneg (hN i) ht.le
    have zn : 0 ≤ (Z i)^2/t^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hkeep : keep i
    · rw [if_pos hkeep,if_neg (not_lt.mpr hkeep.1)]; linarith
    rw [if_neg hkeep]; simp only [zero_add]
    by_cases heavy : 1/2 < p i
    · rw [if_pos heavy]
      have hsq : r^2 ≤ (d i)^2 := by nlinarith [sq_nonneg (d i-r), mul_nonneg hr.le (sub_nonneg.mpr (hd i hi))]
      linarith [one_div_le_one_div_of_le (sq_pos_of_pos hr) hsq]
    rw [if_neg heavy,zero_add]
    by_cases many : t < N i * (d i)^2
    · have h : 1/(d i)^2 ≤ N i/t := (div_le_div_iff₀ hd2 ht).mpr (by simpa only [one_mul] using many.le)
      linarith [show 1/(d i)^2 ≤ N i/t from h]
    have big : t < |Z i| * d i := by
      apply lt_of_not_ge
      intro hh
      exact hkeep ⟨le_of_not_gt heavy,le_of_not_gt many,hh⟩
    have big2 : t^2 ≤ (Z i)^2*(d i)^2 := by
      have comp := pow_le_pow_left₀ ht.le big.le 2
      simpa [mul_pow] using comp
    have h : 1/(d i)^2 ≤ (Z i)^2/t^2 := (div_le_div_iff₀ hd2 (sq_pos_of_pos ht)).mpr (by simpa only [one_mul] using big2)
    linarith [show 1/(d i)^2 ≤ (Z i)^2/t^2 from h]
  have twice : (I.filter (fun i => 1/2 < p i)).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => heavy_unique hp (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2
  have hc : ∑ i∈I, (if 1/2 < p i then 1/r^2 else 0) ≤ 1/r^2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast twice) (by positivity : 0 ≤ 1/r^2)).trans_eq (one_mul _)
  have hn : ∑ i∈I, N i ≤ ∑ i, N i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => hN i
  have hz : ∑ i∈I, (Z i)^2 ≤ ∑ i, (Z i)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => sq_nonneg _
  have hh := Finset.sum_le_sum one
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_filter]
  apply hh.trans
  refine add_le_add (add_le_add (add_le_add_left hc _) ?_) ?_
  · rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hn ht.le
  · rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hz (sq_nonneg _)

end
end GameUniqueness.EquilibriumCertificates
