import MatrixGames.FiniteVarianceDirectionExclusion
import MatrixGames.GameFluctuations
import MatrixGames.AtomicValueCLT
import MatrixGames.SymmetricEndpointMoments

/-! Fluctuations of the original iid matrix game in the units of its
entry law. The index n in these limits represents a board of size n+1. -/
namespace GameUniqueness.UniversalGame
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal

structure ValueLimits (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) : Prop where
  weak : Tendsto (valueLaw μ 0 σ) atTop (𝓝 targetValueLaw)
  moments : ∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
    ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ|^s ∂iidColumns μ (n+1)) atTop
    (𝓝 ((π/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)))
  sd : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*sqrt (variance (boardValue (Nat.succ_pos n))
    (iidColumns μ (n+1)))/σ) atTop (𝓝 (π/2))

/-- The geometric and value conclusions hold for all atomic contents. The
additional support conclusions apply when the diffuse component is positive. -/
structure Theory (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) : Prop where
  exclusion : FeasibleShape.exclusion μ
  value : ValueLimits μ σ
  support_and_value : (AtomicBridge.atomMass μ).toReal<1 → GameFluctuations.Limits μ σ

theorem theory (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ)
    (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) : Theory μ σ := by
  have geom := FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var
  obtain ⟨weak,moments,sd⟩ := AtomicValueCLT.value_limits μ sym h₂ σ hσ var geom
  exact ⟨geom,⟨weak,moments,sd⟩,fun hd => GameFluctuations.of_exclusion μ sym h₂ σ hσ var hd geom⟩

theorem value (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ)
    (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) : ValueLimits μ σ :=
  (theory μ sym h₂ σ hσ var).value

theorem mixed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ)
    (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (hd : (AtomicBridge.atomMass μ).toReal<1) :
    GameFluctuations.Limits μ σ := (theory μ sym h₂ σ hσ var).support_and_value hd

theorem fair_second : Integrable (fun x : ℝ => x^2) SymmetricEndpoint.fairSigns ∧
    (∫ x : ℝ, x^2 ∂SymmetricEndpoint.fairSigns)=1^2 := by
  let μ := SymmetricEndpoint.fairSigns
  have ae : (fun x : ℝ => x^2) =ᵐ[μ] (fun _ => 1) := by
    rw [Filter.EventuallyEq,ae_iff]
    have hs : MeasurableSet {x : ℝ | ¬x^2=1} :=
      (measurableSet_eq_fun (measurable_id.pow_const 2) (measurable_const (a := (1:ℝ)))).compl
    norm_num [μ,SymmetricEndpoint.fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hs]
  have it : Integrable (fun x : ℝ => x^2) μ := (integrable_const 1).congr ae.symm
  exact ⟨it,by rw [integral_congr_ae ae]; simp⟩

/-- For a fair ±1 entry every positive fixed absolute moment of nV and its
standard deviation converge along with the distribution. -/
theorem fair_signs : ValueLimits SymmetricEndpoint.fairSigns 1 :=
  value _ SymmetricEndpoint.fairSigns_symmetric fair_second.1 1 zero_lt_one fair_second.2
end GameUniqueness.UniversalGame
