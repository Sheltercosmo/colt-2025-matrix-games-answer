import MatrixGames.SaddleUniquenessGeometry

open scoped BigOperators
namespace GameUniqueness
variable {ι R C : Type*} [Fintype ι] [Fintype R] [Fintype C]

/-- Midpoint control compares matching coordinates of two strategies. -/
theorem midpoint_localization (p q : ι → ℝ) {a b ν : ℝ}
    (hp : a * ∑ i, (p i)^2 ≤ b+ν) (hq : a * ∑ i, (q i)^2 ≤ b+ν)
    (hm : b-ν ≤ a * ∑ i, ((p i + q i)/2)^2) :
    a * ∑ i, (p i-q i)^2 ≤ 8*ν := by
  have h : (∑ i, (p i-q i)^2) =
      2*(∑ i, (p i)^2) + 2*(∑ i, (q i)^2) - 4*(∑ i, ((p i+q i)/2)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h]
  linarith

noncomputable def largeLabels (q : ι → ℝ) (t : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => t < q i)

theorem missing_labels_cost (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : 0 ≤ t) [DecidableEq ι] :
    (((largeLabels q t \ support p).card : ℕ) : ℝ) * t^2 ≤ ∑ i, (p i-q i)^2 := by
  classical
  let S := largeLabels q t \ support p
  calc
    _ = ∑ _i ∈ S, t^2 := by simp [S]
    _ ≤ ∑ i ∈ S, (p i - q i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_sdiff.mp hi
      have hq : t < q i := (Finset.mem_filter.mp hi'.1).2
      have hpi : p i = 0 := le_antisymm (le_of_not_gt fun h =>
        hi'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hp i)
      rw [hpi]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (add_nonneg (ht.trans hq.le) ht)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg _)

omit [Fintype ι] in
theorem support_difference_of_missing [DecidableEq ι]
    (S L : Finset ι) (u d : ℕ)
    (card_gap : S.card ≤ L.card + u) (missing : (L \ S).card ≤ d) :
    (S \ L).card + (L \ S).card ≤ u + 2*d := by
  have h₁ := Finset.card_sdiff_add_card_inter S L
  have h₂ := Finset.card_sdiff_add_card_inter L S
  rw [Finset.inter_comm L S] at h₂
  omega

/-- A raw surplus of at most d forces cross-player support sizes within d,
and two row optimizers within 2d. Both conclusions hold simultaneously. -/
theorem support_interval_of_surplus {A : R → C → ℝ} {v : ℝ} (d : ℕ)
    (rows : ∀ p, RowOptimalAt A v p → (tightCols A v p).card ≤ (support p).card+d)
    (cols : ∀ q, ColOptimalAt A v q → (tightRows A v q).card ≤ (support q).card+d)
    {p p' : R → ℝ} {q : C → ℝ} (hp : RowOptimalAt A v p) (hp' : RowOptimalAt A v p')
    (hq : ColOptimalAt A v q) :
    (support p).card ≤ (support q).card+d ∧ (support q).card ≤ (support p).card+d ∧
    (support p).card ≤ (support p').card+2*d := by
  have h₁ := (Finset.card_le_card (complementary_slackness hp hq).1).trans (cols q hq)
  have h₂ := (Finset.card_le_card (complementary_slackness hp hq).2).trans (rows p hp)
  have h₃ := (Finset.card_le_card (complementary_slackness hp' hq).2).trans (rows p' hp')
  exact ⟨h₁,h₂,by omega⟩

end GameUniqueness
