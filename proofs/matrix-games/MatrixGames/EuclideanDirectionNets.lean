import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import MatrixGames.ResidualMatrixNormBounds

/-! Internal Euclidean nets of arbitrary subsets of the unit ball.
The cardinal bound keeps the full dimension outside the logarithm. -/
open MeasureTheory Metric Set Module
open scoped ENNReal
namespace GameUniqueness.DirectionNet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem packing (T : Finset E) (unit : ∀ x ∈ T, ‖x‖ ≤ 1) {r : ℝ} (hr : 0<r)
    (sep : ∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) :
    (T.card:ℝ) ≤ ((1+r/2)/(r/2))^(finrank ℝ E) := by
  borelize E
  let m : Measure E := Measure.addHaar
  have hp : 0<r/2 := half_pos hr
  have hP : 0<1+r/2 := by linarith
  have pd : Set.Pairwise (T : Set E) (fun x y => Disjoint (ball x (r/2)) (ball y (r/2))) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by simpa only [add_halves] using sep x hx y hy hxy)
  have sub : (⋃ x ∈ T, ball x (r/2)) ⊆ ball (0:E) (1+r/2) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]; linarith [unit x hx]
  have H := measure_mono (μ:=m) sub
  rw [measure_biUnion_finset pd (fun x _ => measurableSet_ball)] at H
  simp only [m.addHaar_ball_of_pos _ hp,m.addHaar_ball_of_pos _ hP,
    Finset.sum_const,nsmul_eq_mul,←mul_assoc] at H
  have H' := (ENNReal.mul_le_mul_right (measure_ball_pos m (0:E) zero_lt_one).ne'
    measure_ball_lt_top.ne).1 H
  have R := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) H'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal
    (pow_nonneg hp.le _),ENNReal.toReal_ofReal (pow_nonneg hP.le _)] at R
  rwa [div_pow,le_div_iff₀ (pow_pos hp _)]

theorem internal (S : Set E) (unit : ∀ x ∈ S, ‖x‖ ≤ 1) {r : ℝ} (hr : 0<r) :
    ∃ T : Finset E, (↑T : Set E) ⊆ S ∧
      (T.card:ℝ) ≤ ((1+r/2)/(r/2))^(finrank ℝ E) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < r := by
  classical
  let good (T : Finset E) := (↑T : Set E) ⊆ S ∧ ∀ x∈T, ∀ y∈T, x≠y → r≤dist x y
  let C : Set ℕ := {k | ∃ T : Finset E, good T ∧ T.card=k}
  let B := ((1+r/2)/(r/2))^(finrank ℝ E)
  have bnd (T : Finset E) (h : good T) : (T.card:ℝ)≤B :=
    packing T (fun x hx => unit x (h.1 hx)) hr h.2
  have bound : C ⊆ Iic ⌈B⌉₊ := by
    rintro k ⟨T,h,rfl⟩
    exact_mod_cast (bnd T h).trans (Nat.le_ceil B)
  have ne : 0∈C := ⟨∅,by simp [good],rfl⟩
  obtain ⟨k,⟨T,h,rfl⟩,maxi⟩ := Set.exists_max_image C id
    ((Set.finite_Iic _).subset bound) ⟨0,ne⟩
  refine ⟨T,h.1,bnd T h,?_⟩
  intro x hx
  by_contra! far
  have notin : x∉T := fun hin => (not_le_of_gt hr) (by simpa using far x hin)
  have hi : good (insert x T) := by
    refine ⟨?_,?_⟩
    · simpa using (Set.insert_subset hx h.1)
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with eqA|inA
      · subst a
        exact far b ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hab))
      · rcases Finset.mem_insert.mp hb with eqB|inB
        · rw [eqB,dist_comm]; exact far a inA
        · exact h.2 a inA b inB hab
  have too := maxi (insert x T).card ⟨_,hi,rfl⟩
  change (insert x T).card ≤ T.card at too
  rw [Finset.card_insert_of_not_mem notin] at too
  omega

end GameUniqueness.DirectionNet
