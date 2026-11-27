import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Uniform inverse Fourier control from a local Gaussian bound, compact
middle-frequency damping, and pointwise convergence. The latter two bounds
fit a single dimension-independent integrable majorant after rescaling. -/
namespace GameUniqueness.FourierLimit
open Filter MeasureTheory Set
open scoped Topology

noncomputable def cut (T : ℝ) (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Icc (- (T*Real.sqrt n)) (T*Real.sqrt n)).indicator f

theorem expanding_band_L1 (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (χ : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hχ : ∀ n, Measurable (χ n)) (hg : Integrable g)
    (pointwise : ∀ u, Tendsto (fun n => χ n u) atTop (𝓝 (g u)))
    (t₀ T a c : ℝ) (hT : 0 < T) (ha : 0 < a) (hc : 0 < c)
    (low : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ t₀*Real.sqrt (N n) →
      ‖χ n u‖ ≤ Real.exp (-a*u^2))
    (mid : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, t₀*Real.sqrt (N n) ≤ |u| → |u| ≤ T*Real.sqrt (N n) →
      ‖χ n u‖ ≤ Real.exp (-c*(N n))) :
    Tendsto (fun n => ∫ u : ℝ, ‖cut T (N n) (χ n) u-g u‖) atTop (𝓝 0) := by
  let bound := fun u : ℝ => Real.exp (-a*u^2) + Real.exp (-(c/T^2)*u^2) + ‖g u‖
  have hb : Integrable bound :=
    ((integrable_exp_neg_mul_sq ha).add (integrable_exp_neg_mul_sq (div_pos hc (sq_pos_of_pos hT)))).add hg.norm
  have hC (n : ℕ) : Measurable (cut T (N n) (χ n)) := (hχ n).indicator measurableSet_Icc
  have hfar (u : ℝ) : ∀ᶠ n : ℕ in atTop, |u| ≤ T*Real.sqrt (N n) := by
    have lim := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN).eventually_ge_atTop ((|u|/T)^2)
    filter_upwards [lim] with n hn
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (N n))
    have h' := (sq_le_sq₀ (div_nonneg (abs_nonneg _) hT.le) (Real.sqrt_nonneg _)).mp
      (hn.trans hsq.ge)
    linarith [(div_le_iff₀ hT).mp h']
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (F := fun n u => ‖cut T (N n) (χ n) u-g u‖) (f := fun _ => (0:ℝ))
    bound (.of_forall fun n => ((hC n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm) (by
      filter_upwards [low,mid] with n hl hm
      apply ae_of_all
      intro u
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      apply (norm_sub_le _ _).trans
      apply add_le_add_right
      by_cases hh : |u| ≤ T*Real.sqrt (N n)
      · rw [cut,indicator_of_mem (show u ∈ Icc _ _ from abs_le.mp hh)]
        by_cases h : |u| ≤ t₀*Real.sqrt (N n)
        · exact (hl u h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        · have hpow := pow_le_pow_left₀ (abs_nonneg u) hh 2
          rw [sq_abs,mul_pow, Real.sq_sqrt (Nat.cast_nonneg (N n))] at hpow
          have hratio := (div_le_iff₀ (sq_pos_of_pos hT)).mpr (hpow.trans_eq (mul_comm _ _))
          have hprod := mul_le_mul_of_nonneg_left hratio hc.le
          have hh' : Real.exp (-c*(N n)) ≤ Real.exp (-(c/T^2)*u^2) :=
            Real.exp_le_exp.mpr (by convert neg_le_neg hprod using 1 <;> ring)
          exact ((hm u (le_of_not_ge h) hh).trans hh').trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      · have outside : u ∉ Icc (-(T*Real.sqrt (N n))) (T*Real.sqrt (N n)) := fun H => hh (abs_le.mpr H)
        rw [cut,indicator_of_not_mem outside,norm_zero]
        positivity) hb (by
      apply ae_of_all
      intro u
      have eq : (fun n => cut T (N n) (χ n) u) =ᶠ[atTop] (fun n => χ n u) :=
        (hfar u).mono (fun n hn => indicator_of_mem (show u ∈ Icc _ _ from abs_le.mp hn) _)
      have H := ((pointwise u).congr' eq.symm).sub (tendsto_const_nhds (x := g u))
      simpa using H.norm)
  simpa using hconv

/-- The same L¹ error controls every translation phase, including phases that
change with dimension. -/
theorem oscillatory_bound (f : ℝ → ℂ) (z : ℝ) :
    ‖∫ u : ℝ, Complex.exp (((z*u:ℝ):ℂ)*Complex.I) * f u‖ ≤ ∫ u : ℝ, ‖f u‖ := by
  simpa only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul] using
    norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (f := fun u : ℝ => Complex.exp (((z*u:ℝ):ℂ)*Complex.I) * f u)

end GameUniqueness.FourierLimit
