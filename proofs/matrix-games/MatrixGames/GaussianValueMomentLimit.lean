import MatrixGames.AtomlessGeneralPosition
import MatrixGames.FiniteGameEndpointMoments
import MatrixGames.WeakConvergenceOfMoments
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.IntegrableExpMul

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace GameUniqueness

/-- The index k starts at zero and the actual matrix size is k+1. -/
noncomputable def valueLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (m σ : ℝ)
    (k : ℕ) : ProbabilityMeasure ℝ :=
  let n := k+1
  let law : ProbabilityMeasure (Fin n → Fin n → ℝ) :=
    ⟨iidColumns μ n, by
      letI : ∀ _i : Fin n, IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)) :=
        fun _ => Measure.pi.instIsProbabilityMeasure _
      exact Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => Measure.pi (fun _ : Fin n => μ))⟩
  law.map (f := fun b => (n : ℝ) * (boardValue (Nat.zero_lt_succ k) b - m) / σ)
    (by apply Measurable.aemeasurable
        exact (measurable_const.mul ((measurable_boardValue _).sub measurable_const)).div_const σ)

noncomputable def stdGaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
noncomputable def targetValueLaw : ProbabilityMeasure ℝ :=
  stdGaussian.map (f := fun x : ℝ => (Real.pi/2)*x) (measurable_const_mul _).aemeasurable

theorem gaussian_moment_integrable {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ => |x|^s) (stdGaussian : Measure ℝ) := by
  have h (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*x)) (stdGaussian : Measure ℝ) := by
    by_contra hn
    have hh := mgf_gaussianReal (p := (stdGaussian : Measure ℝ)) (X := id)
      (show (stdGaussian : Measure ℝ).map id = gaussianReal 0 1 by simp [stdGaussian]) t
    change (∫ x : ℝ, Real.exp (t*x) ∂(stdGaussian : Measure ℝ)) = _ at hh
    rw [integral_undef hn] at hh
    exact (Real.exp_ne_zero _ hh.symm)
  exact integrable_rpow_abs_of_integrable_exp_mul (X := id) (one_ne_zero : (1:ℝ) ≠ 0)
    (h 1) (h (-1)) hs

private theorem scaled_abs (s x : ℝ) :
    |(Real.pi/2)*x|^s = (Real.pi/2)^s * |x|^s := by
  rw [abs_mul,abs_of_pos (half_pos Real.pi_pos),Real.mul_rpow (half_pos Real.pi_pos).le (abs_nonneg _)]

theorem target_abs_moment {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ, |x|^s ∂(targetValueLaw : Measure ℝ)) =
       (Real.pi/2)^s * ∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ) := by
  have hcont : Continuous (fun x : ℝ => |x|^s) := (Real.continuous_rpow_const hs.le).comp continuous_abs
  rw [targetValueLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_const_mul _).aemeasurable hcont.aestronglyMeasurable]
  simp only [scaled_abs,integral_const_mul]

/-- Actual matrix-value laws, with exactly the two outstanding analytic inputs
to the moment passage: weak value convergence and an eventual higher moment
bound at twice the requested order. -/
theorem iid_fixed_value_moment_of_weak_and_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m σ s : ℝ) (hs : 0 < s)
    (weak : Tendsto (valueLaw μ m σ) atTop (𝓝 targetValueLaw))
    (M : ℝ) (hM : ∀ᶠ k in atTop,
      Integrable (fun x : ℝ => (|x|^s)^2) (valueLaw μ m σ k : Measure ℝ) ∧
      (∫ x : ℝ, (|x|^s)^2 ∂(valueLaw μ m σ k : Measure ℝ)) ≤ M) :
    Tendsto (fun k => ∫ x : ℝ, |x|^s ∂(valueLaw μ m σ k : Measure ℝ)) atTop
      (𝓝 ((Real.pi/2)^s * ∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ))) := by
  have hmeas : Measurable (fun x : ℝ => (|x|^s)^2) :=
    (((Real.continuous_rpow_const hs.le).comp continuous_abs).pow 2).measurable
  have hg : Integrable (fun x : ℝ => (|x|^s)^2) (targetValueLaw : Measure ℝ) := by
    rw [targetValueLaw, ProbabilityMeasure.toMeasure_map,
      integrable_map_measure hmeas.aestronglyMeasurable (measurable_const_mul _).aemeasurable]
    simp only [Function.comp_def,scaled_abs,mul_pow]
    have heq (x : ℝ) : (|x|^s)^2 = |x|^(s*2) := by
      rw [Real.rpow_mul (abs_nonneg x),Real.rpow_two]
    simp only [heq]
    exact (gaussian_moment_integrable (mul_nonneg hs.le (by norm_num))).const_mul _
  rw [← target_abs_moment hs]
  exact Moments.fixed_abs_moment s hs _ _ weak M hg hM

end GameUniqueness
