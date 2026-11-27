import MatrixGames.ProjectionPointConcentration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Transfer the normalized cutoff estimate to fixed-width intervals on the
unscaled input to Fourier smoothing. -/
namespace GameUniqueness.BandScaling
open MeasureTheory Filter Set
open scoped Topology

noncomputable def dilate (r : ℝ) (ν : Measure ℝ) : Measure ℝ := ν.map (r * ·)

instance (r : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (dilate r ν) :=
  isProbabilityMeasure_map (measurable_const_mul r).aemeasurable

theorem char_dilate (r : ℝ) (ν : Measure ℝ) (u : ℝ) :
    charFun (dilate r ν) u = charFun ν (r*u) := charFun_map_mul r u

theorem scale_Icc (f : ℝ → ℝ) (T r : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) :
    r*(∫ t in Icc (-T) T, f (r*t)) = ∫ t in Icc (-(T*r)) (T*r), f t := by
  have hh := intervalIntegral.smul_integral_comp_mul_left (a := -T) (b := T) f r
  have hl : -T ≤ T := by linarith
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le
    (mul_le_mul_of_nonneg_left hl hr),smul_eq_mul,mul_neg,mul_comm r T] at hh
  simpa only [integral_Icc_eq_integral_Ioc] using hh

theorem local_band_difference (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] (hg : Integrable (charFun γ))
    (N : ℕ → ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hL : Tendsto (fun n => ∫ u, ‖FourierLimit.cut T (N n) (charFun (ν n)) u-charFun γ u‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (N n)*(∫ t in Icc (-T) T,
      ‖charFun (dilate (Real.sqrt (N n)) (ν n)) t-charFun (dilate (Real.sqrt (N n)) γ) t‖))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
    _ hL
  intro n
  simp_rw [char_dilate]
  rw [scale_Icc (fun u => ‖charFun (ν n) u-charFun γ u‖) T _ hT (Real.sqrt_nonneg _)]
  let D := Icc (-(T*Real.sqrt (N n))) (T*Real.sqrt (N n))
  have he : (∫ u in D, ‖charFun (ν n) u-charFun γ u‖) =
      ∫ u in D, ‖FourierLimit.cut T (N n) (charFun (ν n)) u-charFun γ u‖ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only [FourierLimit.cut,indicator_of_mem hu]
  rw [he]
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) D :=
    integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  have hf : Integrable (FourierLimit.cut T (N n) (charFun (ν n))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (hc.mono' measurable_charFun.aestronglyMeasurable (.of_forall fun u => norm_charFun_le_one u))
  exact setIntegral_le_integral (hf.sub hg).norm (.of_forall fun _ => norm_nonneg _)

end GameUniqueness.BandScaling
