import MatrixGames.FluctuationMoments
import MatrixGames.JointLimitFromStrategyShape
import MatrixGames.QuantitativeShape

namespace GameUniqueness.FluctuationMoments
open Filter MeasureTheory ProbabilityTheory ActualDeletion ActualSupport Selector Real
open scoped Topology

theorem support_weak_of_joint (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ)
    (joint : Tendsto (fun n : ℕ => JointGameLimit.pairLaw μ (n+1) σ) atTop (𝓝 JointGameLimit.target)) :
    Tendsto (fun n : ℕ => supportLaw μ (n+1)) atTop (𝓝 stdGaussian) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ joint continuous_fst
  have tr : JointGameLimit.target.map continuous_fst.measurable.aemeasurable = stdGaussian := by
    apply Subtype.ext
    change Measure.map Prod.fst ((gaussianReal 0 1).prod _) = _
    simp [stdGaussian]
  rw [tr] at h
  refine h.congr' (.of_forall fun n => ?_)
  apply Subtype.ext
  change Measure.map Prod.fst ((law μ (n+1) (n+1)).map _) = _
  rw [Measure.map_map measurable_fst (JointGameLimit.pairStat_measurable _ σ)]
  rfl

theorem support_variance_of_joint (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (σ : ℝ)
    (joint : Tendsto (fun n : ℕ => JointGameLimit.pairLaw μ (n+1) σ) atTop (𝓝 JointGameLimit.target)) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
        (law μ (n+1) (n+1)) / (n+1:ℕ)) atTop (𝓝 (1/8)) :=
  support_variance_of_weak μ sym (support_weak_of_joint μ σ joint)

theorem value_sd_of_unit_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x : ℝ, x^2 ∂μ)=1)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : QuantitativeShape.exponentialShape μ) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*sqrt (variance (boardValue (Nat.succ_pos n)) (iidColumns μ (n+1))))
      atTop (𝓝 (π/2)) := by
  have H := (QuantitativeShape.value_and_moments μ sym h₂ unit hd shape).2 2 (by norm_num)
  have g : (∫ x : ℝ, x^2 ∂(stdGaussian : Measure ℝ))=1 := GaussianBridge.gaussian_second.2
  simp only [Real.rpow_two,sq_abs,g,mul_one] at H
  simpa only [div_one] using value_sd_of_second μ sym 1 zero_lt_one (by simpa only [div_one] using H)

end GameUniqueness.FluctuationMoments
