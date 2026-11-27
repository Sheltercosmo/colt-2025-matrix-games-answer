import MatrixGames.GordonComparison
import MatrixGames.GaussianAuxiliaryDirections

/-! The Gordon inequality for genuine finite families of Gaussian linear
forms. Only inner products of the coefficient vectors are inputs. -/
namespace GameUniqueness.Gordon
open MeasureTheory ProbabilityTheory Real GaussianCopy Residual SmoothMinimax
open scoped BigOperators ENNReal
noncomputable section
variable {I J U V : Type*} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

theorem gamma_three : MemLp (id : ℝ → ℝ) 3 γ := by
  have mf (t : ℝ) : mgf id γ t = exp (t^2/2) := by
    simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul] using
      (mgf_gaussianReal (μ := 0) (v := 1) (X := id) (Measure.map_id (μ := γ)) t)
  have es : integrableExpSet id γ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply Integrable.of_integral_ne_zero
    exact (mf t).trans_ne (Real.exp_ne_zero _)
  have er : 0 ∈ interior (integrableExpSet id γ) := by simp [es]
  apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable (by norm_num)
    (by norm_num : (3:ℝ≥0∞) ≠ ⊤)).mp
  have h := integrable_pow_abs_of_mem_interior_integrableExpSet er 3
  simpa [←Real.rpow_natCast] using h

theorem gamma_zero : ∫ x : ℝ, x ∂γ = 0 := by
  have h : (∫ x : ℝ, -x ∂γ) = ∫ x : ℝ, x ∂γ := by
    change (∫ x : ℝ, id (-x) ∂γ) = _
    rw [←integral_map (f := id) measurable_neg.aemeasurable measurable_id.aestronglyMeasurable,
      GaussianBridge.gaussian_neg.map_eq]
    rfl
  rw [integral_neg] at h
  linarith

private theorem dot_lp (u : U → ℝ) : MemLp (fun z : U → ℝ => dot z u) 3 (board U) := by
  apply memLp_finset_sum
  intro k _
  simpa [mul_comm,Function.comp_def] using
    (gamma_three.comp_measurePreserving (iid_coordinate γ k)).const_mul (u k)

private theorem coordinate_mean (k : U) : ∫ z : U → ℝ, z k ∂board U = 0 := by
  have mp := iid_coordinate γ k
  change (∫ z : U → ℝ, id (z k) ∂(Measure.pi fun _ : U => γ)) = 0
  rw [←integral_map (f := id) mp.measurable.aemeasurable measurable_id.aestronglyMeasurable,mp.map_eq]
  exact gamma_zero

private theorem dot_zero (u : U → ℝ) : ∫ z : U → ℝ, dot z u ∂board U = 0 := by
  have hx (i : U) : Integrable (fun z : U → ℝ => z i) (board U) :=
    (gamma_three.comp_measurePreserving (iid_coordinate γ i)).integrable (by norm_num)
  unfold dot
  rw [integral_finset_sum _ (fun i _ => (hx i).mul_const (u i))]
  simp only [integral_mul_const,coordinate_mean,zero_mul,Finset.sum_const_zero]

private theorem dot_second (u : U → ℝ) : (∫ z, (dot z u)^2 ∂board U) = energy u := by
  rw [iid_direction_second γ (gamma_three.mono_exponent (by norm_num)) gamma_zero u,
    GaussianBridge.gaussian_second.2,mul_one]

/-- Covariance of two explicit linear projections of the same iid
standard Gaussian vector. -/
theorem gaussian_covariance (u v : U → ℝ) : (∫ z, dot z u * dot z v ∂board U) = dot u v := by
  have hu := (dot_lp u).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)
  have hv := (dot_lp v).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)
  have huv : Integrable (fun z => dot z u*dot z v) (board U) := hu.integrable_mul hv
  have e (z : U → ℝ) : (dot z (u+v))^2 = ((dot z u)^2+(dot z v)^2)+2*(dot z u*dot z v) := by
    simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  have en : energy (u+v) = energy u + energy v + 2*dot u v := by
    simp only [energy,dot,Pi.add_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h := dot_second (u+v)
  simp_rw [e] at h
  rw [integral_add (f := fun z => (dot z u)^2+(dot z v)^2) (hu.integrable_sq.add hv.integrable_sq)
    (huv.const_mul 2),integral_add hu.integrable_sq hv.integrable_sq,integral_const_mul,
    dot_second,dot_second,en] at h
  linarith

/-- Genuine finitely generated Gaussian process on a rectangular index set. -/
def gaussianField (c : I → J → U → ℝ) : Field I J (board U) where
  draw z i j := dot z (c i j)
  meas := by unfold dot; fun_prop
  third i j := dot_lp (c i j)
  center i j := dot_zero (c i j)
  midpoint z k := (sqrt 2)⁻¹*z.1 k+(sqrt 2)⁻¹*z.2 k
  preserves := by
    let h := combine_prod U (sqrt 2)⁻¹ (sqrt 2)⁻¹
    have e : sqrt ((sqrt 2)⁻¹^2+(sqrt 2)⁻¹^2) = 1 := by
      rw [inv_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    rw [e] at h
    simpa only [one_mul,show (fun z : U → ℝ => fun i => z i) = id from rfl,Measure.map_id] using h
  add_copy u v i j := by
    simp only [dot,←Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Finite min-max Gordon inequality, including arbitrary index-dependent
deterministic offsets and different numbers of independent Gaussian
generators. The larger off-row covariance gives the larger expectation. -/
theorem gaussian_minmax [Nonempty I] [Nonempty J]
    (a : I → J → U → ℝ) (b : I → J → V → ℝ) (offset : I → J → ℝ)
    (same : ∀ i j l, dot (a i j) (a i l) = dot (b i j) (b i l))
    (cross : ∀ i j k l, dot (a i j) (a k l) ≤ dot (b i j) (b k l)) :
    (∫ z, finiteMinMax (fun i j => offset i j+dot z (a i j)) ∂board U) ≤
      ∫ z, finiteMinMax (fun i j => offset i j+dot z (b i j)) ∂board V := by
  have cmp := finite_comparison (gaussianField a) (gaussianField b)
    (fun i j l => (gaussian_covariance _ _).trans ((same i j l).trans (gaussian_covariance _ _).symm))
    (fun i j k l => (gaussian_covariance _ _).le.trans ((cross i j k l).trans (gaussian_covariance _ _).ge))
    offset 1
  change (∫ z : U → ℝ, finiteMinMax (fun i j => offset i j+dot z (a i j)*1) ∂board U) ≤
    ∫ z : V → ℝ, finiteMinMax (fun i j => offset i j+dot z (b i j)*1) ∂board V at cmp
  simpa only [mul_one] using cmp

end
end GameUniqueness.Gordon
