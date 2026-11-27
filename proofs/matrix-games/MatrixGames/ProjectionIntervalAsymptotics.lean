import MatrixGames.ProjectionPointConcentration
import MatrixGames.FejerSmoothing
import MatrixGames.FourierBandScaling
import MatrixGames.FourierIntervalLocalLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! Uniform Gaussian reference probabilities on shrinking intervals and
their use in the local limit theorem for actual projections. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
namespace GameUniqueness.Projection

theorem reference_charFun (V : ℝ≥0) (u : ℝ) :
    charFun (gaussianReal 0 V) u = ((Real.exp (-(u^2/2)*(V:ℝ)):ℝ):ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem reference_pdf_uniform {V : ℝ≥0} (hV : V ≠ 0) :
    UniformContinuous (gaussianPDFReal 0 V) := by
  have hv : 0 < (V:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hV)
  let c := (Real.sqrt (2*Real.pi*(V:ℝ)))⁻¹
  let a := (2*(V:ℝ))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have H : (gaussianPDFReal 0 V) = fun x : ℝ => c*Real.exp (-a*x^2) := by
    funext x
    unfold gaussianPDFReal a c
    simp only [sub_zero]
    congr 2
    ring
  rw [H]
  apply (show Continuous (fun x : ℝ => c*Real.exp (-a*x^2)) by fun_prop).uniformContinuous_of_tendsto_cocompact
  simpa using (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha 0).const_mul c

theorem reference_interval_density {V : ℝ≥0} (hV : V ≠ 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlarge : Tendsto r atTop atTop)
    {L : ℝ} (hL : 0 < L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ,
      |r n*(gaussianReal 0 V).real (Icc z (z+L/r n)) - L*gaussianPDFReal 0 V z| ≤ ε := by
  intro ε hε
  let η := ε/L
  have hη : 0 < η := div_pos hε hL
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuous_iff.mp (reference_pdf_uniform hV) η hη
  have hratio : Tendsto (fun n => L/r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlarge
  filter_upwards [hratio.eventually_lt_const hδ] with n hn
  intro z
  let S := Icc z (z+L/r n)
  let p := gaussianPDFReal 0 V
  have hlen : volume.real S = L/r n := by
    simp [S,Real.volume_real_Icc_of_le (show z ≤ z+L/r n by linarith [div_pos hL (hr n)])]
  have he (x : ℝ) (hx : x ∈ S) : |p x-p z| ≤ η := by
    have hdist : dist x z < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    exact (H hdist).le
  have hp : IntegrableOn p S := (integrable_gaussianPDFReal 0 V).integrableOn
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simp [S,Measure.restrict_apply_univ]⟩
  have h' : |(∫ x in S, p x) - (L/r n)*p z| ≤ (L/r n)*η := by
    rw [←hlen,←smul_eq_mul,←setIntegral_const,←integral_sub hp (integrable_const _),
      ←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hI := integral_mono_ae (hp.sub (integrable_const (p z))).norm
      (integrable_const η) ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono he)
    simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,Pi.sub_apply] using hI
  have hprob : (gaussianReal 0 V).real S = ∫ x in S, p x := by
    rw [measureReal_def,gaussianReal_apply_eq_integral 0 hV,ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg 0 V)
  change |r n*(gaussianReal 0 V).real S - L*p z| ≤ _
  rw [hprob]
  have heq : r n*(L/r n)=L := by field_simp [(hr n).ne']
  have hbound := mul_le_mul_of_nonneg_left h' (hr n).le
  rw [←abs_of_pos (hr n),←abs_mul] at hbound
  simp only [abs_of_pos (hr n),mul_sub,←mul_assoc,heq] at hbound
  apply hbound.trans_eq
  dsimp [η]
  field_simp

theorem dilate_projectionLaw {I : Type*} [Fintype I] (μ : Measure ℝ)
    (r : ℝ) (v : I → ℝ) :
    BandScaling.dilate r (WeightedChar.projectionLaw μ v) =
      WeightedChar.projectionLaw μ (fun i => r*v i) := by
  have hv : Measurable (fun x : I → ℝ => ∑ j, v j*x j) := by fun_prop
  have hm : Measurable (fun x : ℝ => r*x) := by fun_prop
  unfold BandScaling.dilate WeightedChar.projectionLaw
  rw [Measure.map_map hm hv]
  congr 1
  funext x
  simp [Function.comp_def,Finset.mul_sum,mul_assoc]

theorem dilated_window (μ : Measure ℝ) {r : ℝ} (hr : 0 < r) (z L : ℝ) :
    FejerSmoothing.intervalMass (BandScaling.dilate r μ) 0 L z =
      μ.real (Icc (z/r) (z/r+L/r)) := by
  have hm : Measurable (fun x : ℝ => r*x) := by fun_prop
  simp only [FejerSmoothing.intervalMass,add_zero,BandScaling.dilate,
    map_measureReal_apply hm measurableSet_Icc]
  apply congrArg μ.real
  ext x
  change z ≤ r*x ∧ r*x ≤ z+L ↔ z/r ≤ x ∧ x ≤ z/r+L/r
  rw [div_le_iff₀ hr,←add_div,le_div_iff₀ hr,mul_comm r x]

theorem density_of_interval_comparison (ν : ℕ → Measure ℝ) (V : ℝ≥0) (hV : V ≠ 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlarge : Tendsto r atTop atTop)
    {L : ℝ} (hL : 0 < L)
    (compare : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ,
      r n*|FejerSmoothing.intervalMass (BandScaling.dilate (r n) (ν n)) 0 L z -
        FejerSmoothing.intervalMass (BandScaling.dilate (r n) (gaussianReal 0 V)) 0 L z| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ,
      |r n*(BandScaling.dilate (r n) (ν n)).real (Icc z (z+L)) -
        L*gaussianPDFReal 0 V (z/r n)| ≤ ε := by
  intro ε hε
  filter_upwards [compare (ε/2) (by positivity),
    reference_interval_density hV r hr hlarge hL (ε/2) (by positivity)] with n hc hd
  intro z
  have hg := hd (z/r n)
  rw [←dilated_window (gaussianReal 0 V) (hr n)] at hg
  have hh := hc z
  rw [←abs_of_pos (hr n),←abs_mul,mul_sub] at hh
  simp only [abs_of_pos (hr n)] at hh
  simpa [FejerSmoothing.intervalMass] using (abs_sub_le
    (r n*FejerSmoothing.intervalMass (BandScaling.dilate (r n) (ν n)) 0 L z)
    (r n*FejerSmoothing.intervalMass (BandScaling.dilate (r n) (gaussianReal 0 V)) 0 L z)
    (L*gaussianPDFReal 0 V (z/r n))).trans ((add_le_add hh hg).trans_eq (by ring))

/-- Uniform probability comparison for all moving closed intervals of any
fixed width, including width zero. Both sides refer to actual probability
laws. The entries of the tested row are independent of the fixed direction. -/
theorem halfNormal_interval_gaussian (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (Vpos : 0 < ∫ x : ℝ, x^2 ∂μ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |sqrt (N n)*v n w.1-sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0)) (a b : ℝ) (hab : a ≤ b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ, sqrt (N n)*
      |FejerSmoothing.intervalMass (BandScaling.dilate (sqrt (N n)) (WeightedChar.projectionLaw μ (v n))) a b z -
       FejerSmoothing.intervalMass (BandScaling.dilate (sqrt (N n)) (gaussianReal 0 ⟨_,Vpos.le⟩)) a b z| ≤ ε := by
  let V : ℝ≥0 := ⟨_,Vpos.le⟩
  letI (n : ℕ) : IsProbabilityMeasure (WeightedChar.projectionLaw μ (v n)) := by
    unfold WeightedChar.projectionLaw
    apply isProbabilityMeasure_map
    apply Measurable.aemeasurable
    fun_prop
  have hg : Integrable (fun u : ℝ => Real.exp (-(u^2/2)*(V:ℝ))) := by
    convert integrable_exp_neg_mul_sq (half_pos Vpos) using 2 with u
    congr 1
    change -(u^2/2)*(∫ x : ℝ, x^2 ∂μ) = _
    ring
  apply LocalLimit.interval_of_band _ _ _ N hpos _ a b hab
  · rw [show charFun (gaussianReal 0 V) = (fun t : ℝ => ((Real.exp (-(t^2/2)*(V:ℝ)):ℝ):ℂ)) from
      funext (reference_charFun V)]
    exact hg.ofReal
  · intro T ht
    simp_rw [reference_charFun]
    exact gaussian_band_L1 μ sym h₂ Vpos N hN hpos v unit P idx gauss cost T ht

/-- Interval local limit for Sₙ = Σⱼ √N vₙⱼ Xⱼ, uniform in the interval
origin. The Gaussian density is evaluated at z/√N and has variance EX². -/
theorem halfNormal_projection_interval_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (Vpos : 0 < ∫ x : ℝ, x^2 ∂μ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |sqrt (N n)*v n w.1-sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0)) {L : ℝ} (hL : 0 < L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ,
      |sqrt (N n)*(WeightedChar.projectionLaw μ (fun j => sqrt (N n)*v n j)).real (Icc z (z+L)) -
        L*gaussianPDFReal 0 ⟨_,Vpos.le⟩ (z/sqrt (N n))| ≤ ε := by
  let V : ℝ≥0 := ⟨_,Vpos.le⟩
  have hV : V ≠ 0 := by
    intro h
    have h' := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
    exact Vpos.ne' h'
  have hr (n) : 0 < sqrt (N n) := sqrt_pos.mpr (by exact_mod_cast hpos n)
  have hlarge : Tendsto (fun n => sqrt (N n)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
  have H := density_of_interval_comparison (fun n => WeightedChar.projectionLaw μ (v n)) V hV
    (fun n => sqrt (N n)) hr hlarge hL
    (halfNormal_interval_gaussian μ sym h₂ Vpos N hN hpos v unit P idx gauss cost 0 L hL.le)
  simpa only [dilate_projectionLaw] using H

end GameUniqueness.Projection
