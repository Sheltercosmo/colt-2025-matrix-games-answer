import MatrixGames.EquilibriumCertificates.EvidenceConcentration
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Relative entropy of a normalized positive likelihood -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory InformationTheory Real Set
open scoped ENNReal

/-- The reverse Kullback–Leibler divergence equals the expected normalized
negative log likelihood of a probability density bounded away from zero. -/
theorem klDiv_withDensity_eq_loss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Ω→ℝ) (hm : Measurable M) (b : ℝ) (bp : 0<b)
    (lower : ∀ x, b≤M x) (mass : ∫⁻ x, ENNReal.ofReal (M x) ∂μ = 1) :
    klDiv μ (μ.withDensity (fun x => ENNReal.ofReal (M x))) =
      ENNReal.ofReal (∫ x, likelihoodLoss (M x) ∂μ) := by
  let f (x : Ω) := ENNReal.ofReal (M x)
  let ν := μ.withDensity f
  have pos x := bp.trans_le (lower x)
  have fm : Measurable f := ENNReal.measurable_ofReal.comp hm
  have ac : μ ≪ ν := withDensity_absolutelyContinuous' fm.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (pos x)).ne')
  letI : IsProbabilityMeasure ν := ⟨by simpa [ν,f,withDensity_apply] using mass⟩
  have eq : llr μ ν =ᵐ[μ] fun x => -log (M x) := by
    filter_upwards [neg_llr ac,Measure.rnDeriv_withDensity μ fm] with x hx dx
    change -llr μ ν x=log ((μ.withDensity f).rnDeriv μ x).toReal at hx
    rw [dx,ENNReal.toReal_ofReal (pos x).le] at hx
    linarith
  obtain ⟨im,em,il⟩ := integrals_of_evidence (μ:=μ) M hm b bp lower mass
  have integ : Integrable (llr μ ν) μ := il.neg.congr eq.symm
  change klDiv μ ν=_
  rw [klDiv_of_ac_of_integrable ac integ,integral_congr_ae eq]
  simp only [integral_neg,measureReal_univ_eq_one,add_sub_cancel_right]
  unfold likelihoodLoss
  have affine : Integrable (fun x => M x-1) μ := im.sub (integrable_const (1:ℝ))
  rw [integral_sub affine il,integral_sub im (integrable_const (1:ℝ)),em]
  simp

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

