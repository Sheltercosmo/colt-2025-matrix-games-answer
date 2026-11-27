import MatrixGames.WinningStrategyShape
import MatrixGames.MixedLawSupportVariance
import MatrixGames.StandardizedValueMoments
import MatrixGames.SymmetricSupportWindow

/-! Joint distribution, variances, and every positive absolute value
moment in a single proposition on the original iid boards. -/
namespace GameUniqueness.GameFluctuations
open MeasureTheory ProbabilityTheory ActualDeletion ActualSupport Selector Filter Real
open scoped Topology
structure Limits (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) : Prop where
  joint : Tendsto (fun n : ℕ => JointGameLimit.pairLaw μ (n+1) σ) atTop (𝓝 JointGameLimit.target)
  support_variance : Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
    (law μ (n+1) (n+1))/(n+1:ℕ)) atTop (𝓝 (1/8))
  value_sd : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*sqrt
    (variance (boardValue (Nat.succ_pos n)) (iidColumns μ (n+1)))/σ) atTop (𝓝 (π/2))
  value_moments : ∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
    ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ|^s ∂iidColumns μ (n+1)) atTop
    (𝓝 ((π/2)^s * ∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)))

theorem of_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : QuantitativeShape.exponentialShape μ) :
    Limits μ σ := by
  have joint := JointGameLimit.joint_of_shape μ sym h₂ σ hσ var hd (QuantitativeShape.in_probability μ shape)
  obtain ⟨mom,sd⟩ := StandardValueMoments.value_moments_and_sd μ sym h₂ σ hσ var hd shape
  exact ⟨joint,MixedSupportMoments.variance_of_joint μ sym hd σ joint,sd,mom⟩

theorem of_exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (geom : FeasibleShape.exclusion μ) :
    Limits μ σ := of_shape μ sym h₂ σ hσ var hd
      (FeasibleShape.of_exclusion μ sym h₂ (var ▸ sq_pos_of_pos hσ) hd geom)

end GameUniqueness.GameFluctuations
