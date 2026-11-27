import MatrixGames.CoupledClippedRowEnergy
import MatrixGames.FiniteVarianceApproximation
import MatrixGames.PayoffVarianceNormalization

namespace GameUniqueness.UniformCalibration
open MeasureTheory ProbabilityTheory Real Set Filter FiniteVarianceApproximation CoupledClipping
  AuxiliaryRowEnergy Residual GaussianCopy
open scoped Topology NNReal

private theorem proxy_mono {μ : Measure ℝ} {b d : ℝ≥0} (sg : HasSubgaussianMGF id b μ) (h : b≤d) :
    HasSubgaussianMGF id d μ :=
  ⟨sg.integrable_exp_mul,fun s => (sg.mgf_le s).trans (exp_le_exp.mpr (by gcongr))⟩

theorem bounded_calibration (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (sym : MeasurePreserving (fun x : ℝ => -x) ν ν) {b : ℝ≥0} (sg : HasSubgaussianMGF id b ν)
    (unit : (∫ x : ℝ, x^2 ∂ν)=1) (q : ℝ) (hq : q<1/2) : ∃ D>0, calibrated ν q D := by
  let b' := max 1 b
  let e := 1/2-q
  have he : 0<e := sub_pos.mpr hq
  let D := sqrt (24*exp ((b':ℝ)/2)/e)
  have Dp : 0<D := sqrt_pos.mpr (by positivity)
  have Dsq : D^2 = 24*exp ((b':ℝ)/2)/e := sq_sqrt (by positivity)
  have cal : 1/2-(24/D^2)*exp ((b':ℝ)/2)=q := by
    rw [Dsq]; field_simp [he.ne']; dsimp [e]; ring
  refine ⟨D,Dp,?_⟩
  intro J _ w hw
  have L : MemLp id 2 ν := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    (PayoffLaws.second_of_proxy ν sg)
  rw [←cal]
  exact mean_energy (mixedLaw (J:=J) ν)
    (fun j => by cases j with | none => exact GaussianBridge.gaussian_neg | some _ => exact sym)
    (fun j => by cases j with | none => exact Gordon.gamma_three.mono_exponent (by norm_num) | some _ => exact L)
    (fun j => by cases j with | none => exact Gordon.gamma_zero | some _ => exact PayoffLaws.mean_zero ν sym)
    (fun j => by cases j with | none => exact GaussianBridge.gaussian_second.2 | some _ => exact unit)
    (fun j => by cases j with
                 | none => exact proxy_mono PayoffLaws.gaussian_proxy (le_max_left ..)
                 | some _ => exact proxy_mono sg (le_max_right ..)) w hw Dp

/-- One cutoff works for every sufficiently high normalized truncation
of the entry law, uniformly in the number and weights of retained cells. -/
theorem eventual_calibrated (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : (∫ x : ℝ, x^2 ∂μ)=1) (q : ℝ) (hq : q<1/2) :
    ∃ D>0, ∀ᶠ R : ℕ in atTop, calibrated (approxLaw μ R) q D := by
  let e := (1/2-q)/8
  have he : 0<e := by dsimp [e]; linarith
  let τ := e/(1+1/e)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have mulτ : (1+1/e)*τ=e := by dsimp [τ]; field_simp; ring
  have slack : (1+e)*q+(1+1/e)*τ ≤ 1/2-e := by
    rw [mulτ]
    nlinarith only [mul_le_mul_of_nonneg_left hq.le he.le,show 8*e=1/2-q by dsimp [e]; ring,he.le]
  have small := (actual_error_tendsto μ h₂ unit).eventually_lt_const (show 0<τ/4 by positivity)
  have positive := (scale_tendsto μ h₂ unit).eventually_const_lt zero_lt_one
  obtain ⟨S,hs,ps⟩ := (small.and positive).exists
  obtain ⟨b,_,sg⟩ := approx_proxy μ sym S
  obtain ⟨D,hd,ref⟩ := bounded_calibration _ (approx_symmetric μ sym S) sg (standardized μ S ps)
    (1/2-e) (by linarith)
  refine ⟨D,hd,?_⟩
  have L (R : ℕ) : MemLp (standard μ R) 2 μ := by
    obtain ⟨_,_,h⟩ := approx_proxy μ sym R
    have I := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (PayoffLaws.second_of_proxy _ h)
    exact I.comp_measurePreserving (show MeasurePreserving (standard μ R) μ (approxLaw μ R) from
      ⟨standard_measurable ..,rfl⟩)
  have c (R : ℕ) : (∫ x, standard μ R x ∂μ)=0 := by
    have H := integral_map (μ:=μ) (f:=id) (standard_measurable μ R).aemeasurable measurable_id.aestronglyMeasurable
    exact H.symm.trans (PayoffLaws.mean_zero _ (approx_symmetric μ sym R))
  have eI (R : ℕ) : Integrable (fun x => |x-standard μ R x|^2) μ := by
    simp only [sq_abs]
    exact (((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h₂).sub (L R)).integrable_sq
  filter_upwards [small] with R hr
  have diff := (L R).sub (L S)
  apply compare μ (standard μ R) (standard μ S) (standard_measurable ..) (standard_measurable ..)
    diff _ hd.le he (τ:=τ) _ ref slack
  · rw [integral_sub ((L R).integrable one_le_two) ((L S).integrable one_le_two),c,c,sub_self]
  · have bound := integral_mono diff.integrable_sq (((eI R).const_mul 2).add ((eI S).const_mul 2))
      (fun x => show (standard μ R x-standard μ S x)^2 ≤ 2*|x-standard μ R x|^2+2*|x-standard μ S x|^2 by
        simp only [sq_abs]; nlinarith only [sq_nonneg (2*x-standard μ R x-standard μ S x)])
    simp only [Pi.add_apply,integral_add ((eI R).const_mul 2) ((eI S).const_mul 2),integral_const_mul] at bound
    simp only [Pi.sub_apply] at bound
    linarith only [bound,hs,hr]
end GameUniqueness.UniformCalibration
