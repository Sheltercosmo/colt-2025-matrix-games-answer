import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Uniform smoothing of observation laws

A bounded test applied after uniform dithering has Lipschitz constant
one over the window length. Integrating this bound against any coupling
turns mean absolute error into a bound on every smoothed event.
-/

namespace GameUniqueness.EquilibriumCertificates.UniformSmoothing
open MeasureTheory Set intervalIntegral
open scoped NNReal Interval
noncomputable section

def average (r : ℝ) (f : ℝ→ℝ) (x : ℝ) := (∫ u in x-r..x+r, f u)/(2*r)

theorem locally_integrable {f : ℝ→ℝ} (mf : Measurable f) (hf : ∀ x,f x∈Icc 0 1)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  apply IntegrableOn.intervalIntegrable
  have hu : IntegrableOn (fun _ : ℝ => (1:ℝ)) [[a,b]] volume :=
    (continuous_const : Continuous fun _ : ℝ => (1:ℝ)).continuousOn.integrableOn_Icc
  exact hu.mono' mf.aestronglyMeasurable (ae_of_all _ fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf x).1] using (hf x).2)

theorem between {f : ℝ→ℝ} (mf : Measurable f) (hf : ∀ x,f x∈Icc 0 1)
    {a b : ℝ} (h : a≤b) :
    (∫ u in a..b, f u)∈Icc 0 (b-a) := by
  refine ⟨integral_nonneg_of_forall h fun x => (hf x).1,?_⟩
  have ub := integral_mono_on h (locally_integrable mf hf a b)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun x _ => (hf x).2)
  simpa using ub

theorem average_range {r : ℝ} (hr : 0<r) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) (x : ℝ) : average r f x ∈ Icc 0 1 := by
  have b := between mf hf (show x-r≤x+r by linarith)
  exact ⟨div_nonneg b.1 (by positivity), (div_le_one (by positivity)).mpr (by linarith [b.2])⟩

theorem average_shift {r : ℝ} (hr : 0<r) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) (x y : ℝ) :
    |average r f x-average r f y| ≤ |x-y|/(2*r) := by
  wlog h : x≤y generalizing x y
  · simpa only [abs_sub_comm (average r f y),abs_sub_comm y x] using this y x (le_of_not_ge h)
  have l := between mf hf (show x-r≤y-r by linarith)
  have u := between mf hf (show x+r≤y+r by linarith)
  have id := integral_interval_sub_interval_comm (locally_integrable mf hf (x-r) (x+r))
    (locally_integrable mf hf (y-r) (y+r)) (locally_integrable mf hf (x-r) (y-r))
  rw [average,average,←sub_div,abs_div,abs_of_pos (show 0<2*r by positivity),
    div_le_div_iff_of_pos_right (by positivity),id,abs_of_nonpos (sub_nonpos.mpr h)]
  exact abs_le.mpr ⟨by linarith [l.1,u.2],by linarith [u.1,l.2]⟩

theorem average_continuous {r : ℝ} (hr : 0<r) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) : Continuous (average r f) := by
  let c : ℝ≥0 := ⟨(2*r)⁻¹,by positivity⟩
  apply (show LipschitzWith c (average r f) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [c,Real.dist_eq,div_eq_mul_inv,mul_comm] using average_shift hr mf hf x y

/-- The same bound holds for all bounded tests and all couplings, including
couplings between atomic and continuous observation laws. -/
theorem coupled_tests {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω→ℝ} (mx : Measurable X) (my : Measurable Y)
    (distance : Integrable (fun w => |X w-Y w|) μ)
    {r : ℝ} (hr : 0<r) {f : ℝ→ℝ} (mf : Measurable f) (hf : ∀ x,f x∈Icc 0 1) :
    |(∫ w,average r f (X w) ∂μ)-∫ w,average r f (Y w) ∂μ| ≤ (∫ w,|X w-Y w| ∂μ)/(2*r) := by
  have avg := average_continuous hr mf hf
  have finite {Z : Ω→ℝ} (mz : Measurable Z) : Integrable (fun w => average r f (Z w)) μ := by
    apply (integrable_const (1:ℝ)).mono' (avg.measurable.comp mz).aestronglyMeasurable
    exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg (average_range hr mf hf (Z w)).1] using (average_range hr mf hf (Z w)).2
  rw [←integral_sub (finite mx) (finite my),←MeasureTheory.integral_div]
  exact MeasureTheory.abs_integral_le_integral_abs.trans
    (integral_mono ((finite mx).sub (finite my)).abs (distance.div_const _) fun w => average_shift hr mf hf _ _)

/-- A single fresh uniform perturbation on the window of radius r. -/
def jitter (r : ℝ) : Measure ℝ := ENNReal.ofReal ((2*r)⁻¹) • volume.restrict (Ioc (-r) r)

theorem jitter_probability {r : ℝ} (hr : 0<r) : IsProbabilityMeasure (jitter r) := by
  constructor
  simp only [jitter,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc]
  rw [←ENNReal.ofReal_mul (by positivity),show r- -r=2*r by ring,inv_mul_cancel₀ (by positivity)]
  norm_num

theorem jitter_integral {r : ℝ} (hr : 0<r) (f : ℝ→ℝ) (x : ℝ) :
    (∫ z,f (x+z) ∂jitter r)=average r f x := by
  have p : 0≤(2*r)⁻¹ := by positivity
  rw [jitter,MeasureTheory.integral_smul_measure,ENNReal.toReal_ofReal p]
  change (2*r)⁻¹*(∫ z in Ioc (-r) r,f (x+z))=_
  rw [←integral_of_le (show -r≤r by linarith),integral_comp_add_left]
  simp only [average,sub_eq_add_neg,div_eq_mul_inv]
  ring_nf

/-- The distribution seen by the learner after adding independent uniform
noise to an input observation. -/
def smoothedLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω→ℝ) (r : ℝ) : Measure ℝ :=
  (μ.prod (jitter r)).map (fun z => X z.1+z.2)

theorem smoothed_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω→ℝ} (mx : Measurable X) {r : ℝ} (hr : 0<r) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) :
    (∫ u,f u ∂smoothedLaw μ X r)=∫ w,average r f (X w) ∂μ := by
  letI := jitter_probability hr
  have mv : Measurable (fun z : Ω×ℝ => X z.1+z.2) := (mx.comp measurable_fst).add measurable_snd
  have int : Integrable (fun z : Ω×ℝ => f (X z.1+z.2)) (μ.prod (jitter r)) := by
    apply (integrable_const (1:ℝ)).mono' (mf.comp mv).aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf _).1] using (hf (X z.1+z.2)).2
  rw [smoothedLaw,integral_map mv.aemeasurable mf.aestronglyMeasurable,integral_prod _ int]
  simp only [jitter_integral hr]

theorem smoothed_test_distance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω→ℝ} (mx : Measurable X) (my : Measurable Y)
    (distance : Integrable (fun w => |X w-Y w|) μ)
    {r : ℝ} (hr : 0<r) {f : ℝ→ℝ} (mf : Measurable f) (hf : ∀ x,f x∈Icc 0 1) :
    |(∫ z,f z ∂smoothedLaw μ X r)-(∫ z,f z ∂smoothedLaw μ Y r)| ≤ (∫ w,|X w-Y w| ∂μ)/(2*r) := by
  rw [smoothed_integral mx hr mf hf,smoothed_integral my hr mf hf]
  exact coupled_tests mx my distance hr mf hf

end
end GameUniqueness.EquilibriumCertificates.UniformSmoothing
