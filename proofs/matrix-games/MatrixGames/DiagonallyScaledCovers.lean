import MatrixGames.EuclideanDirectionNets
import MatrixGames.LatticeShellNet
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Internal covers after a coordinate dilation. The cost of refining any
ordinary ball is proportional to the determinant, uniformly in dimension. -/
namespace GameUniqueness.DiagonalCover
open Finset Real Set Metric MeasureTheory LatticeShellNet
open scoped ENNReal

noncomputable def dilate {s : ℕ} (m : Fin s → ℝ) : E s →ₗ[ℝ] E s :=
  Matrix.toEuclideanLin (Matrix.diagonal m)

theorem apply_coord {s : ℕ} (m : Fin s → ℝ) (x : E s) (i : Fin s) :
    dilate m x i=m i*x i := by simp [dilate,Matrix.toEuclideanLin_apply,Matrix.mulVec_diagonal]

private theorem packing {s : ℕ} (m : Fin s → ℝ) (hm : ∀ j, 1≤m j) (c : E s)
    (T : Finset (E s)) {r : ℝ} (hr : 0<r) (near : ∀ x ∈ T, dist x c≤r)
    (sep : ∀ x∈T, ∀ y∈T, x≠y → r≤dist (dilate m x) (dilate m y)) :
    (T.card:ℝ) ≤ 3^s * ∏ j, m j := by
  let f := dilate m
  let ν : Measure (E s) := Measure.addHaar
  have det : LinearMap.det f=∏ j, m j := by
    simp [f,dilate,Matrix.toEuclideanLin_eq_toLin,LinearMap.det_toLin]
  have pm : 0<∏ j, m j := prod_pos fun j _ => zero_lt_one.trans_le (hm j)
  have hp : 0<r/2 := half_pos hr
  have hr' : 0<3*(r/2) := by positivity
  have expand (x y : E s) : dist x y ≤ dist (f x) (f y) := by
    rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
    apply sqrt_le_sqrt
    apply sum_le_sum
    intro i _
    simp only [f,apply_coord,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos (zero_lt_one.trans_le (hm i))]
    apply pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) (hm i))
  let U := fun x : E s => f ⁻¹' ball (f x) (r/2)
  have disj : Set.Pairwise (T:Set (E s)) (fun x y => Disjoint (U x) (U y)) := by
    intro x hx y hy ne
    exact Disjoint.preimage f (ball_disjoint_ball (by simpa only [add_halves] using sep x hx y hy ne))
  have sub : (⋃ x∈T, U x) ⊆ ball c (3*(r/2)) := by
    refine iUnion₂_subset fun x hx y hy => ?_
    have b : dist (f y) (f x)<r/2 := hy
    exact (dist_triangle y x c).trans_lt (by linarith only [(expand y x).trans_lt b,near x hx])
  have H := measure_mono (μ:=ν) sub
  rw [measure_biUnion_finset disj (fun x _ => measurableSet_ball.preimage f.continuous_of_finiteDimensional.measurable)] at H
  simp only [U,ν.addHaar_preimage_linearMap (det.trans_ne pm.ne'),det,abs_of_pos (inv_pos.mpr pm),
    ν.addHaar_ball_of_pos _ hp,ν.addHaar_ball_of_pos _ hr',finrank_euclideanSpace_fin,
    sum_const,nsmul_eq_mul,←mul_assoc] at H
  have Q := (ENNReal.mul_le_mul_right (measure_ball_pos ν (0:E s) zero_lt_one).ne' measure_ball_lt_top.ne).1 H
  have R := ENNReal.toReal_mono ENNReal.ofReal_ne_top Q
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (inv_pos.mpr pm).le,
    ENNReal.toReal_ofReal (pow_nonneg hp.le _),ENNReal.toReal_ofReal (pow_nonneg hr'.le _),mul_pow] at R
  rw [ENNReal.toReal_ofReal (by positivity)] at R
  have b := le_of_mul_le_mul_right R (pow_pos hp s)
  exact (div_le_iff₀ pm).mp (by simpa only [div_eq_mul_inv] using b)

theorem internal {s : ℕ} (m : Fin s → ℝ) (hm : ∀ j, 1≤m j) (c : E s)
    (S : Set (E s)) {r : ℝ} (hr : 0<r) (near : ∀ x∈S, dist x c≤r) :
    ∃ T : Finset (E s), (T:Set (E s)) ⊆ S ∧ (T.card:ℝ) ≤ 3^s*∏ j,m j ∧
      ∀ x∈S, ∃ y∈T, dist (dilate m x) (dilate m y)≤r := by
  classical
  let good (T : Finset (E s)) := (T:Set (E s)) ⊆ S ∧
    ∀ x∈T, ∀ y∈T, x≠y → r≤dist (dilate m x) (dilate m y)
  let C : Set ℕ := {k | ∃ T : Finset (E s), good T ∧ T.card=k}
  let B : ℝ := 3^s*∏ j,m j
  have bnd (T : Finset (E s)) (h : good T) : (T.card:ℝ)≤B :=
    packing m hm c T hr (fun x hx => near x (h.1 hx)) h.2
  have bound : C ⊆ Set.Iic ⌈B⌉₊ := by
    rintro k ⟨T,h,rfl⟩
    exact_mod_cast (bnd T h).trans (Nat.le_ceil B)
  have ne : 0∈C := ⟨∅,by simp [good]⟩
  obtain ⟨k,⟨T,h,rfl⟩,maxi⟩ := Set.exists_max_image C id ((Set.finite_Iic _).subset bound) ⟨0,ne⟩
  refine ⟨T,h.1,bnd T h,?_⟩
  intro x hx
  by_contra! far
  have notin : x∉T := fun hin => (not_le_of_gt hr) (by simpa using (far x hin).le)
  have hi : good (insert x T) := by
    refine ⟨?_,?_⟩
    · simpa using (Set.insert_subset hx h.1)
    · intro a ha b hb hab
      rcases mem_insert.mp ha with eqA|inA
      · subst a
        exact (far b ((mem_insert.mp hb).resolve_left (Ne.symm hab))).le
      · rcases mem_insert.mp hb with eqB|inB
        · rw [eqB,dist_comm]; exact (far a inA).le
        · exact h.2 a inA b inB hab
  have too := maxi (insert x T).card ⟨_,hi,rfl⟩
  change (insert x T).card ≤ T.card at too
  rw [card_insert_of_not_mem notin] at too
  omega

end GameUniqueness.DiagonalCover
