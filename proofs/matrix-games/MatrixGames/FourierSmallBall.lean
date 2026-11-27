import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Explicit nonnegative Fourier smoothing on the real line for arbitrary
cell laws, with estimates uniform in the center. -/
open MeasureTheory Set Real
open scoped ComplexConjugate
namespace GameUniqueness.FourierSmallBall

noncomputable def phase (t x : ℝ) : ℂ := Complex.exp (↑(t*x)*Complex.I)
theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private theorem phase_sub (t s x : ℝ) : phase t x * conj (phase s x) = phase (t-s) x := by
  simp only [phase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_add]
  congr 1
  push_cast
  ring
private theorem phase_shift (t x z : ℝ) : phase t (x-z) = phase t (-z) * phase t x := by
  rw [phase,phase,phase,←Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def freq (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private instance (T : ℝ) : IsFiniteMeasure (freq T) :=
  ⟨by simp [freq,Measure.restrict_apply_univ,Real.volume_Ioc]⟩

private theorem freq_mass {T : ℝ} (hT : 0 ≤ T) : (freq T).real univ = T := by
  simp [freq,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hT]

noncomputable def amplitude (T x : ℝ) : ℂ := ∫ t, phase t x ∂freq T
noncomputable def fejer (T x : ℝ) : ℝ := ‖amplitude T x‖^2

theorem amp_bound {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : ‖amplitude T x‖ ≤ T := by
  apply (norm_integral_le_integral_norm _).trans_eq
  simp [phase_norm,integral_const,freq_mass hT]

theorem amp_meas (T z : ℝ) : Measurable (fun x => amplitude T (x-z)) := by
  have h : Continuous (fun p : ℝ×ℝ => phase p.2 (p.1-z)) := by unfold phase; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := freq T)).measurable

private theorem fejer_int (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    Integrable (fun x => fejer T (x-z)) μ :=
  (integrable_const (T^2)).mono' ((amp_meas T z).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by
      simp only [fejer,Real.norm_eq_abs,abs_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (amp_bound hT _) _)

theorem fejer_identity (μ : Measure ℝ) [IsProbabilityMeasure μ] (T z : ℝ) :
    ((∫ x, fejer T (x-z) ∂μ : ℝ):ℂ) =
      ∫ p : ℝ×ℝ, phase (p.1-p.2) (-z) * charFun μ (p.1-p.2) ∂(freq T).prod (freq T) := by
  let mT := freq T
  let F := fun x (p : ℝ×ℝ) => phase (p.1-p.2) (x-z)
  have hF : Integrable (Function.uncurry F) (μ.prod (mT.prod mT)) := by
    apply (integrable_const (1:ℝ)).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [F,phase,Function.uncurry]
      fun_prop
    · exact ae_of_all _ fun p => (phase_norm _ _).le
  have h1 x : (↑(fejer T (x-z)) : ℂ) = ∫ p, F x p ∂mT.prod mT := by
    rw [fejer,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    unfold amplitude
    rw [←integral_conj,←integral_prod_mul]
    exact integral_congr_ae (ae_of_all _ fun p => phase_sub _ _ _)
  have h2 (p : ℝ×ℝ) : (∫ x, F x p ∂μ) = phase (p.1-p.2) (-z)*charFun μ (p.1-p.2) := by
    dsimp [F]
    simp_rw [phase_shift]
    rw [integral_const_mul,charFun_apply_real]
    simp [phase]
  rw [←integral_complex_ofReal]
  simp_rw [h1]
  rw [integral_integral_swap hF]
  simp_rw [h2]
  rfl

private theorem band_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} :
    IntegrableOn (fun t : ℝ => ‖charFun μ t‖) (Icc (-T) T) := by
  apply (integrableOn_const (μ := volume) (C := (1:ℝ)) (s := Icc (-T) T)).2
    (Or.inr measure_Icc_lt_top) |>.mono'
  · exact measurable_charFun.norm.aestronglyMeasurable
  · apply ae_of_all
    intro t
    simpa only [norm_norm] using norm_charFun_le_one (μ := μ) t

/-- The entire expected translated kernel is bounded by the integral of the
absolute characteristic function over its finite frequency support. -/
theorem fejer_mean_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    (∫ x, fejer T (x-z) ∂μ) ≤ T * ∫ t in Icc (-T) T, ‖charFun μ t‖ := by
  let mT := freq T
  let g := fun t => ‖charFun μ t‖
  have h0 : 0 ≤ ∫ x, fejer T (x-z) ∂μ := integral_nonneg fun x => sq_nonneg _
  have hnorm : (∫ x, fejer T (x-z) ∂μ) = ‖((∫ x, fejer T (x-z) ∂μ : ℝ):ℂ)‖ := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  rw [hnorm,fejer_identity]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,phase_norm,one_mul]
  have hg : Integrable (fun p : ℝ×ℝ => g (p.1-p.2)) (mT.prod mT) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (measurable_charFun.comp (measurable_fst.sub measurable_snd)).norm.aestronglyMeasurable
    · exact ae_of_all _ fun p => by simpa [g] using norm_charFun_le_one (μ := μ) (p.1-p.2)
  change (∫ p : ℝ×ℝ, g (p.1-p.2) ∂mT.prod mT) ≤ _
  rw [integral_prod_symm _ hg]
  have h (s : ℝ) (hs : s ∈ Ioc 0 T) :
      (∫ t, g (t-s) ∂mT) ≤ ∫ t in Icc (-T) T, g t := by
    change (∫ t in Ioc 0 T, g (t-s)) ≤ _
    rw [←intervalIntegral.integral_of_le hT,intervalIntegral.integral_comp_sub_right,
      intervalIntegral.integral_of_le (sub_le_sub_right hT s)]
    apply setIntegral_mono_set (band_integrable μ) (ae_of_all _ fun _ => norm_nonneg _) 
    apply Filter.Eventually.of_forall
    intro x hx
    exact ⟨by linarith [hx.1,hs.2],by linarith [hx.2,hs.1]⟩
  have Hb := integral_mono_ae hg.integral_prod_right (integrable_const (∫ t in Icc (-T) T, g t))
    ((ae_restrict_mem measurableSet_Ioc).mono h)
  simpa [mT,g,integral_const,freq_mass hT,smul_eq_mul] using Hb

private theorem set_mass_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    (z : ℝ) (S : Set ℝ) (hS : MeasurableSet S) (q : ℝ) (hq : ∀ x ∈ S, q ≤ fejer T (x-z)) :
    μ.real S*q ≤ T * ∫ t in Icc (-T) T, ‖charFun μ t‖ := by
  have h := integral_mono ((integrable_const q).indicator hS) (fejer_int μ hT z)
    (fun x => by
      by_cases hx : x ∈ S
      · simpa only [indicator_of_mem hx] using hq x hx
      · simp only [indicator_of_not_mem hx]
        exact sq_nonneg _)
  rw [integral_indicator_const q hS,smul_eq_mul] at h
  exact h.trans (fejer_mean_bound μ hT z)

private theorem fejer_zero {T : ℝ} (hT : 0 ≤ T) : fejer T 0 = T^2 := by
  simp [fejer,amplitude,phase,integral_const,freq_mass hT,Complex.real_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hT]

/-- Squared Fourier integral of the uniform probability law on [0,T]. -/
noncomputable def kernel (T x : ℝ) := fejer T x/T^2
theorem kernel_nonneg (T x : ℝ) : 0 ≤ kernel T x := div_nonneg (sq_nonneg _) (sq_nonneg _)
theorem kernel_zero {T : ℝ} (hT : 0 < T) : kernel T 0 = 1 := by
  rw [kernel,fejer_zero hT.le,div_self (pow_ne_zero _ hT.ne')]

/-- No regularity or moment hypothesis on the probability measure is
needed. The estimate holds for every atom center with constant one. -/
theorem singleton_le_band (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T) (z : ℝ) :
    μ.real {z} ≤ (∫ t in Icc (-T) T, ‖charFun μ t‖)/T := by
  have H := set_mass_bound μ hT.le z {z} (measurableSet_singleton z) (T^2) (by
    rintro _ rfl
    simp [fejer_zero hT.le])
  apply (le_div_iff₀ hT).2
  apply le_of_mul_le_mul_left (a := T) _ hT
  linarith only [H]

theorem kernel_window {T x : ℝ} (hT : 0 < T) (hx : |x| ≤ 1/T) :
    (T/2)^2 ≤ fejer T x := by
  have hph : Integrable (fun t => phase t x) (freq T) := by
    apply (integrable_const (1:ℝ)).mono'
    · apply Continuous.aestronglyMeasurable
      unfold phase
      fun_prop
    · exact ae_of_all _ fun t => (phase_norm _ _).le
  have hre : (amplitude T x).re = ∫ t, cos (t*x) ∂freq T := by
    simpa only [amplitude,phase,RCLike.re_eq_complex_re,Complex.exp_ofReal_mul_I_re]
      using (integral_re hph).symm
  have hc : Integrable (fun t => cos (t*x)) (freq T) := (integrable_const (1:ℝ)).mono'
    ((continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun t => abs_cos_le_one _)
  have hp : (fun _ : ℝ => (1/2:ℝ)) ≤ᵐ[freq T] (fun t => cos (t*x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))] with t ht
    have hprod : |t*x| ≤ 1 := by
      rw [abs_mul,abs_of_pos ht.1]
      exact (mul_le_mul ht.2 hx (abs_nonneg _) hT.le).trans_eq (by field_simp)
    have hsq := (sq_le_one_iff_abs_le_one _).2 hprod
    have h := one_sub_sq_div_two_le_cos (x := t*x)
    change (1/2:ℝ) ≤ cos (t*x)
    linarith
  have H := integral_mono_ae (integrable_const _) hc hp
  rw [integral_const,freq_mass hT.le,smul_eq_mul,←hre] at H
  apply pow_le_pow_left₀ (by positivity) _ 2
  exact (by simpa only [mul_one_div] using H : T/2 ≤ (amplitude T x).re).trans
    (Complex.re_le_norm _)

/-- Concentration estimate on any interval of radius 1/T. The proof uses
positivity of the averaged cosine near its center. -/
theorem interval_le_band (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T) (z : ℝ) :
    μ.real {x : ℝ | |x-z| ≤ 1/T} ≤ 4*(∫ t in Icc (-T) T, ‖charFun μ t‖)/T := by
  have H := set_mass_bound μ hT.le z {x : ℝ | |x-z| ≤ 1/T}
    (measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const)
    ((T/2)^2) (fun x hx => kernel_window hT hx)
  apply (le_div_iff₀ hT).2
  apply le_of_mul_le_mul_left (a := T) _ hT
  linarith only [H]

end GameUniqueness.FourierSmallBall
