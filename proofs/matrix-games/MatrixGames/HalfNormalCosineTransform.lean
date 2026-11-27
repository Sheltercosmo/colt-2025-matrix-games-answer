import MatrixGames.HalfNormalStrategyNorm
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Exact cosine transform and its stability on empirical couplings for
the normalized positive part of a standard Gaussian. -/
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
namespace GameUniqueness.HalfNormal

private theorem integrable_cos_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (h : Measurable f) : Integrable (fun x => cos (f x)) μ :=
  (integrable_const (1:ℝ)).mono' (continuous_cos.measurable.comp h).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using abs_cos_le_one (f x))

theorem gaussian_cos (t : ℝ) :
    (∫ z : ℝ, cos (t*z) ∂gaussianReal 0 1) = Real.exp (-(t^2)/2) := by
  let f := fun z : ℝ => Complex.exp ((↑(t*z) : ℂ)*Complex.I)
  have hf : Integrable f (gaussianReal 0 1) := by
    apply (integrable_const (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [f]
      fun_prop
    · apply ae_of_all
      intro z
      exact (Complex.norm_exp_ofReal_mul_I _).le
  have hr := integral_re hf
  change (∫ z, (f z).re ∂gaussianReal 0 1) = (∫ z, f z ∂gaussianReal 0 1).re at hr
  simp only [f,Complex.exp_ofReal_mul_I_re] at hr
  rw [hr]
  have hc := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at hc
  simp only [Complex.ofReal_mul]
  rw [hc]
  simp [Complex.exp_re,←Complex.ofReal_pow]
  ring

/-- Convolution-free cosine transform, including the positive part's half
atom at zero. -/
theorem halfNormal_cos (u : ℝ) :
    (∫ z, cos (u*(sqrt 2*max z 0)) ∂gaussianReal 0 1) = (1+Real.exp (-(u^2)))/2 := by
  let γ := gaussianReal 0 1
  let f := fun z : ℝ => cos (u*(sqrt 2*max z 0))
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hi : Integrable f γ := integrable_cos_of (by fun_prop)
  have mp : Measure.map (fun z : ℝ => -z) γ = γ := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
    norm_num at h
    exact h
  have hneg : MeasurePreserving (fun z : ℝ => -z) γ γ := ⟨measurable_neg,mp⟩
  have hIneg : Integrable (fun z => f (-z)) γ := (hneg.integrable_comp hm.aestronglyMeasurable).2 hi
  have hs : (∫ z, f (-z) ∂γ) = ∫ z, f z ∂γ := by
    rw [←integral_map hneg.measurable.aemeasurable hm.aestronglyMeasurable,mp]
  have hpoint z : f z + f (-z) = 1 + cos ((u*sqrt 2)*z) := by
    by_cases h : 0 ≤ z
    · simp [f,max_eq_left h, max_eq_right (neg_nonpos.mpr h),mul_assoc,add_comm]
    · simp [f,max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),
        mul_assoc]
  have hlin : Integrable (fun z : ℝ => cos ((u*sqrt 2)*z)) γ := integrable_cos_of (by fun_prop)
  have H : (∫ z, f z + f (-z) ∂γ) = ∫ z, 1 + cos ((u*sqrt 2)*z) ∂γ := by simp_rw [hpoint]
  rw [integral_add hi hIneg,hs,integral_add (integrable_const _) hlin,integral_const,
    measureReal_univ_eq_one,one_smul] at H
  rw [show (∫ z, cos ((u*sqrt 2)*z) ∂γ) = _ from gaussian_cos _] at H
  rw [show -((u*sqrt 2)^2)/2 = -(u^2) by rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring] at H
  change (∫ z, f z ∂γ) = _
  linarith

theorem cos_dist (u x y : ℝ) : |cos (u*x)-cos (u*y)| ≤ |u| * |x-y| := by
  have hl : LipschitzWith 1 Real.cos := by
    apply lipschitzWith_of_nnnorm_deriv_le differentiable_cos
    intro t
    change ‖deriv Real.cos t‖ ≤ (1:ℝ)
    simpa [Real.deriv_cos,Real.norm_eq_abs] using abs_sin_le_one t
  have h := hl.dist_le_mul (u*x) (u*y)
  simpa [Real.dist_eq,←mul_sub,abs_mul] using h

/-- The cost in this bound is the first absolute moment of the coupling
error. The estimate is uniform simultaneously in arbitrary real frequencies. -/
theorem halfNormal_cos_coupling {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : MeasurePreserving Z μ (gaussianReal 0 1))
    (hI : Integrable (fun w => |Y w-sqrt 2*max (Z w) 0|) μ) (u : ℝ) :
    |(∫ w, cos (u*Y w) ∂μ) - (1+Real.exp (-(u^2)))/2| ≤
      |u| * ∫ w, |Y w-sqrt 2*max (Z w) 0| ∂μ := by
  let g := fun z : ℝ => cos (u*(sqrt 2*max z 0))
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hgi : Integrable (fun w => g (Z w)) μ :=
    integrable_cos_of (measurable_const.mul (measurable_const.mul (hZ.measurable.max measurable_const)))
  have hg : (∫ w, g (Z w) ∂μ) = (1+Real.exp (-(u^2)))/2 := by
    rw [←integral_map hZ.measurable.aemeasurable hgm.aestronglyMeasurable,hZ.map_eq]
    exact halfNormal_cos u
  rw [←hg,←integral_sub (integrable_cos_of (measurable_const.mul hY)) hgi,←integral_const_mul]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono
  · exact ((integrable_cos_of (measurable_const.mul hY)).sub hgi).norm
  · exact hI.const_mul _
  · intro w
    exact cos_dist u (Y w) _

theorem empirical_cos_coupling {n : ℕ} (b : Fin n → ℝ)
    (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P]
    (hindex : ∀ j : Fin n, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹)
    (hz : P.map Prod.snd = gaussianReal 0 1) (u : ℝ) :
    |(∑ j, cos (u*b j))/(n:ℝ) - (1+Real.exp (-(u^2)))/2| ≤
      |u| * ∫ w : Fin n × ℝ, |b w.1-sqrt 2*max w.2 0| ∂P := by
  have hm : Measurable (fun j : Fin n => b j) := measurable_of_finite _
  have hY : Integrable (fun w : Fin n × ℝ => b w.1) P := by
    have mp : MeasurePreserving Prod.fst P (P.map Prod.fst) := ⟨measurable_fst,rfl⟩
    exact (mp.integrable_comp hm.aestronglyMeasurable).2 Integrable.of_finite
  have hZ₀ : Integrable (fun z : ℝ => sqrt 2*max z 0) (gaussianReal 0 1) := by
    apply Integrable.of_integral_ne_zero
    rw [Shape.gaussian_direction_mean]
    positivity
  have mpZ : MeasurePreserving Prod.snd P (gaussianReal 0 1) := ⟨measurable_snd,hz⟩
  have hZ : Integrable (fun w : Fin n × ℝ => sqrt 2*max w.2 0) P :=
    (mpZ.integrable_comp hZ₀.aestronglyMeasurable).2 hZ₀
  have H := halfNormal_cos_coupling P (fun t => b t.1) Prod.snd (hm.comp measurable_fst)
    mpZ (hY.sub hZ).abs u
  have Hindex : (∫ w : Fin n × ℝ, cos (u*b w.1) ∂P) = (∑ j, cos (u*b j))/(n:ℝ) := by
    rw [←integral_map (f := fun j : Fin n => cos (u*b j)) measurable_fst.aemeasurable
      Integrable.of_finite.aestronglyMeasurable,integral_fintype _ Integrable.of_finite]
    simp only [hindex,smul_eq_mul,←Finset.mul_sum,div_eq_inv_mul]
  rwa [Hindex] at H

end GameUniqueness.HalfNormal
