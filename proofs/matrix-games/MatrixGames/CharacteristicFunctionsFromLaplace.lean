import MatrixGames.LaplacePolynomialApproximation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace GameUniqueness.Curtiss
noncomputable section
open MeasureTheory Filter Complex
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω]

private def phase (x : ℝ) := exp (I*x)
private theorem phase_int (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => phase (f x)) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    dsimp [phase]; fun_prop
  · filter_upwards with x
    simp [phase,norm_exp]

private def term (m j : ℕ) : ℂ := ((m+1).choose j : ℂ) * I^j*(1-I)^(m+1-j)
private def rate (m j : ℕ) : ℝ := (j:ℝ)/((m+1:ℕ):ℝ)

private theorem poly_int (μ : Measure Ω) (f : Ω → ℝ)
    (ii : ∀ r : ℝ, Integrable (fun x => Real.exp (r*f x)) μ) (m : ℕ) :
    Integrable (fun x => laplacePoly m (f x)) μ ∧
    (∫ x, laplacePoly m (f x) ∂μ) = ∑ j ∈ Finset.range (m+2),
      term m j*((∫ x, Real.exp (rate m j * f x) ∂μ):ℂ) := by
  let g := fun j x => term m j*(Real.exp (rate m j * f x):ℂ)
  have hi (j : ℕ) : Integrable (g j) μ := ((ii (rate m j)).ofReal).const_mul _
  have he : (fun x => laplacePoly m (f x)) = fun x => ∑ j ∈ Finset.range (m+2), g j x :=
    funext fun x => laplacePoly_expansion _ _
  rw [he]
  refine ⟨integrable_finset_sum _ (fun j _ => hi j),?_⟩
  rw [integral_finset_sum _ (fun j _ => hi j)]
  exact Finset.sum_congr rfl fun j _ => by simp only [g,integral_const_mul,integral_complex_ofReal]

private theorem integral_error (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (ii : ∀ r : ℝ, Integrable (fun x => Real.exp (r*f x)) μ) (m : ℕ) :
    dist (∫ x, laplacePoly m (f x) ∂μ) (∫ x, phase (f x) ∂μ) ≤
      2/((m+1:ℕ):ℝ)*((∫ x, Real.exp (4*f x) ∂μ)+(∫ x, Real.exp ((-4)*f x) ∂μ)) := by
  rw [dist_eq_norm,← integral_sub (poly_int μ f ii m).1 (phase_int μ hf),
    ←integral_add (ii 4) (ii (-4)),←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (((ii 4).add (ii (-4))).const_mul _)
  filter_upwards with x
  apply (approx_phase m (f x)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change Real.exp (4*|f x|) ≤ Real.exp (4*f x)+Real.exp ((-4)*f x)
  by_cases h : 0 ≤ f x
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-4)*f x)]
  · rw [abs_of_neg (lt_of_not_ge h),mul_neg,←neg_mul]; linarith [Real.exp_pos (4*f x)]

/-- Convergence of all real exponential tests implies convergence of the
Fourier test for the same real observable, on general probability spaces. -/
theorem phase_of_laplace (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (f : Ω → ℝ) (hf : Measurable f)
    (ip : ∀ n (t:ℝ), Integrable (fun z => Real.exp (t*f z)) (P n))
    (iq : ∀ t:ℝ, Integrable (fun z => Real.exp (t*f z)) Q)
    (L : ∀ t:ℝ, Tendsto (fun n => ∫ z, Real.exp (t*f z) ∂P n) atTop
      (𝓝 (∫ z, Real.exp (t*f z) ∂Q))) :
    Tendsto (fun n => ∫ z, exp (I*f z) ∂P n) atTop (𝓝 (∫ z, exp (I*f z) ∂Q)) := by
  let M := (∫ z, Real.exp (4*f z) ∂Q)+(∫ z, Real.exp ((-4)*f z) ∂Q)
  have H := (L 4).add (L (-4))
  have B := H.eventually_lt_const (show M < M+1 by linarith)
  have poly (m : ℕ) : Tendsto (fun n => ∫ z, laplacePoly m (f z) ∂P n) atTop
      (𝓝 (∫ z, laplacePoly m (f z) ∂Q)) := by
    simp_rw [(poly_int (P _) f (ip _) m).2,(poly_int Q f iq m).2]
    apply tendsto_finset_sum
    intro j _
    simp_rw [integral_complex_ofReal]
    exact (continuous_ofReal.continuousAt.tendsto.comp (L (rate m j))).const_mul _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (6*(|M|+1)/ε)
  have hm' : 2/((m+1:ℕ):ℝ)*(M+1) < ε/3 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ)< ↑(m+1))]
    have h := (div_lt_iff₀ hε).mp hm
    push_cast
    calc
      2*(M+1) ≤ 2*(|M|+1) := mul_le_mul_of_nonneg_left (add_le_add_right (le_abs_self M) 1) zero_le_two
      _ = 6*(|M|+1)/3 := by ring
      _ < (m:ℝ)*ε/3 := div_lt_div_of_pos_right h (by norm_num)
      _ < _ := by linarith only [hε]
  filter_upwards [B,(Metric.tendsto_nhds.mp (poly m) (ε/3) (by positivity))] with n hn hc
  have ha := integral_error (P n) hf (ip n) m
  have hb := integral_error Q hf iq m
  have ha' := mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ (2:ℝ)/(↑(m+1):ℝ))
  have hb' : 2/((m+1:ℕ):ℝ)*M ≤ 2/((m+1:ℕ):ℝ)*(M+1) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have tr := dist_triangle4 (∫ z, phase (f z) ∂P n) (∫ z, laplacePoly m (f z) ∂P n)
    (∫ z, laplacePoly m (f z) ∂Q) (∫ z, phase (f z) ∂Q)
  rw [dist_comm (∫ z, laplacePoly m (f z) ∂P n)] at ha
  change dist (∫ z, phase (f z) ∂P n) (∫ z, phase (f z) ∂Q) < ε
  change _ ≤ 2/((m+1:ℕ):ℝ)*M at hb
  linarith

end
end GameUniqueness.Curtiss
