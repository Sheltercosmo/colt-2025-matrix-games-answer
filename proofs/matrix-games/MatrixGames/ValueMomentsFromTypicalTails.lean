import MatrixGames.RareEventValueMomentBounds
import MatrixGames.GaussianValueMomentLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! A Gaussian upper tail on typical boards and an exponentially rare complement
upgrade the weak value limit to convergence of every fixed absolute moment. -/
namespace GameUniqueness
open MeasureTheory Filter Set
open scoped Topology

/-- A typical-board Gaussian tail with a separately controlled rare event.
The event, constants and cutoff may depend on the cell law. -/
structure TypicalValueBounds (μ : Measure ℝ) where
  exceptional (k : ℕ) : Set (Fin (k+1) → Fin (k+1) → ℝ)
  measurable : ∀ k, MeasurableSet (exceptional k)
  C : ℝ
  c : ℝ
  K : ℝ
  a : ℝ
  c_pos : 0 < c
  K_nonneg : 0 ≤ K
  a_pos : 0 < a
  rare : ∀ᶠ k in atTop, (iidColumns μ (k+1)).real (exceptional k) ≤ C*Real.exp (-c*(k+1))
  tail : ∀ᶠ k in atTop, ∀ t > 0, (iidColumns μ (k+1)).real
    ((exceptional k)ᶜ ∩ {b | t < |((k+1:ℕ):ℝ)*boardValue (Nat.succ_pos k) b|}) ≤ K*Real.exp (-a*t^2)

noncomputable def gaussianMomentBound (r K a : ℝ) : ℝ :=
  r * ∫ t : ℝ in Ioi 0, K * (t^(r-1) * Real.exp (-a*t^2))

theorem gaussian_tail_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {r K a : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (ha : 0 < a)
    (hi : Integrable (fun x => f x ^ r) ν)
    (tail : ∀ t > 0, ν.real {x | t < f x} ≤ K * Real.exp (-a*t^2)) :
    ∫ x, f x^r ∂ν ≤ gaussianMomentBound r K a := by
  let g := fun t : ℝ => K * (t^(r-1) * Real.exp (-a*t^2))
  have hgi : IntegrableOn g (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha (by linarith : -1 < r-1)).const_mul K
  have hgn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
      with t ht
    exact mul_nonneg hK (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
  change _ ≤ r * ∫ t in Ioi 0, g t
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le (integral_nonneg_of_ae hgn))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => Real.rpow_nonneg (hn x) r),
    lintegral_rpow_eq_lintegral_meas_lt_mul ν (.of_forall hn) hf.aemeasurable hr,
    ENNReal.ofReal_mul hr.le, ofReal_integral_eq_lintegral_ofReal hgi hgn]
  apply mul_le_mul_left'
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
    with t ht
  rw [← ofReal_measureReal]
  calc
    _ ≤ ENNReal.ofReal (K*Real.exp (-a*t^2)) * ENNReal.ofReal (t^(r-1)) :=
      mul_le_mul_right' (ENNReal.ofReal_le_ofReal (tail t ht)) _
    _ = _ := by rw [← ENNReal.ofReal_mul (mul_nonneg hK (Real.exp_pos _).le)]
                congr 1; dsimp [g]; ring

private abbrev BoardAt (k : ℕ) := Fin (k+1) → Fin (k+1) → ℝ

private noncomputable def scaledValue (k : ℕ) (b : BoardAt k) : ℝ :=
  ((k+1:ℕ):ℝ) * boardValue (Nat.succ_pos k) b

private theorem measurable_scaledValue (k : ℕ) : Measurable (scaledValue k) :=
  measurable_const.mul (measurable_boardValue _)

private theorem valueLaw_standard (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    (valueLaw μ 0 1 k : Measure ℝ) = (iidColumns μ (k+1)).map (scaledValue k) := by
  simp only [valueLaw,ProbabilityMeasure.toMeasure_map,sub_zero,div_one]
  rfl

/-- Uniform Gaussian tails on typical boards and exponentially rare exceptional boards,
together with the weak value limit, suffice for every fixed positive absolute moment.
The entries only need a second moment at most one. The board dimension is `k+1`. -/
theorem iid_fixed_moments_of_weak_and_good_tails
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : (∫ x, x^2 ∂μ) ≤ 1)
    (weak : Tendsto (valueLaw μ 0 1) atTop (𝓝 targetValueLaw))
    (E : (k : ℕ) → Set (Fin (k+1) → Fin (k+1) → ℝ)) (meas : ∀ k, MeasurableSet (E k))
    (C c K a : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (ha : 0 < a)
    (rare : ∀ᶠ k in atTop, (iidColumns μ (k+1)).real (E k) ≤ C*Real.exp (-c*(k+1)))
    (tail : ∀ᶠ k in atTop, ∀ t > 0, (iidColumns μ (k+1)).real
      ((E k)ᶜ ∩ {b | t < |((k+1:ℕ):ℝ)*boardValue (Nat.succ_pos k) b|}) ≤ K*Real.exp (-a*t^2)) :
    ∀ s : ℝ, 0 < s → Tendsto (fun k : ℕ =>
      ∫ b, |((k+1:ℕ):ℝ)*boardValue (Nat.succ_pos k) b|^s ∂(iidColumns μ (k+1))) atTop
      (𝓝 ((Real.pi/2)^s * ∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ))) := by
  intro s hs
  let r := s*2
  have hr : 0 < r := mul_pos hs (by norm_num)
  have rareLim := iid_rare_moment_tendsto_zero μ h₂ unit r hr C c hc E rare
  have hrare := rareLim.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  have ht : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hpow (x : ℝ) : (|x|^s)^2 = |x|^r := by
    rw [Real.rpow_mul (abs_nonneg _),Real.rpow_two]
  have hcont (p : ℝ) (hp : 0 ≤ p) : Continuous (fun x : ℝ => |x|^p) :=
    (Real.continuous_rpow_const hp).comp continuous_abs
  have hconv := iid_fixed_value_moment_of_weak_and_bound μ 0 1 s hs weak
    (1 + gaussianMomentBound r K a) (by
      filter_upwards [tail,hrare,ht.eventually_ge_atTop r] with k hk hsmall hdim
      let ν := iidColumns μ (k+1)
      letI : IsProbabilityMeasure ν := by
        dsimp [ν,iidColumns]
        letI : ∀ _i : Fin (k+1), IsProbabilityMeasure (Measure.pi fun _ : Fin (k+1) => μ) :=
          fun _ => Measure.pi.instIsProbabilityMeasure _
        exact Measure.pi.instIsProbabilityMeasure _
      let f := fun b => |scaledValue k b|
      have hf : Measurable f := (measurable_scaledValue k).abs
      have hi : Integrable (fun b => f b ^ r) ν :=
        (iid_scaled_moment_polynomial μ h₂ unit (Nat.succ_pos k) r hr.le
          (by push_cast at hdim ⊢; linarith)).1
      have good := gaussian_tail_integral_bound (ν.restrict (E k)ᶜ) f hf (fun _ => abs_nonneg _)
        hr hK ha hi.integrableOn (by
          intro t ht
          rw [measureReal_restrict_apply' (meas k).compl,inter_comm]
          exact hk t ht)
      simp only [hpow,valueLaw_standard,
        integrable_map_measure (hcont r hr.le).aestronglyMeasurable (measurable_scaledValue k).aemeasurable,
        integral_map (measurable_scaledValue k).aemeasurable (hcont r hr.le).aestronglyMeasurable]
      refine ⟨hi,?_⟩
      change ∫ b, f b ^ r ∂ν ≤ _
      rw [← integral_add_compl (meas k) hi]
      exact add_le_add (le_of_lt hsmall) good)
  simpa only [valueLaw_standard,integral_map (measurable_scaledValue _).aemeasurable
    (hcont s hs.le).aestronglyMeasurable,scaledValue] using hconv

end GameUniqueness
