import MatrixGames.EquilibriumCertificates.TwoActionCompetitiveUpper
import MatrixGames.EquilibriumCertificates.CompetitiveScaleLower

/-! # The price of adapting to the payoff scale in a two-by-two game -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open Real
open scoped NNReal ENNReal

/-- The optimal competitive ratio has the order of one plus an iterated
logarithm of the noise-to-accuracy ratio divided by the confidence logarithm.
The upper side is achieved by the measurable, matrix-independent dyadic rule. -/
theorem two_action_adaptation {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε)
    (hd : 0<δ) (small : δ≤1/10) :
    let scale := 1+log (2+log (2+(c:ℝ)/ε^2))/log (1/δ)
    ENNReal.ofReal (scale/3000000001) ≤ competitive 2 2 c ε δ ∧
      competitive 2 2 c ε δ ≤ ENNReal.ofReal ((905216*extractionConstant)*scale) :=
  ⟨competitive_scale_lower hc he hd small,Dyadic.competitive_upper hc he hd small⟩

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

