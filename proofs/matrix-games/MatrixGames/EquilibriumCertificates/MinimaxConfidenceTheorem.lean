import MatrixGames.EquilibriumCertificates.ConfidenceEpisodeCost
import MatrixGames.EquilibriumCertificates.RenewalRule

/-! # The minimax price of confidence for rectangular noisy matrix games -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]

/-- An almost surely terminating rule attains the confidence decomposition
with a uniform bound in every matrix and every admissible observation law. -/
theorem confidence_procedure {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    ∃ P : Rule n m,globallyCorrect P c ε δ ∧ ∀ (B : Fin n → Fin m → ℝ) (E : CellLaws B c),
      expected P E ≤ (2*ENNReal.ofReal confidenceEpisodeFactor)*
        (minimax n m c ε (1/10)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)) := by
  obtain ⟨T,budget⟩ := exists_confidence_episode (n:=n) (m:=m) hc he hd small
  have accept (B : Fin n→Fin m→ℝ) (E : CellLaws B c) :
      (2:ℝ≥0∞)⁻¹ ≤ law E ((fun ω => atStage T.policy ω T.horizon) ⁻¹' T.accepted) := by
    have h := ENNReal.ofReal_le_ofReal (T.risk B E).1
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    simpa only [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat] using h
  have bad (B : Fin n→Fin m→ℝ) (E : CellLaws B c) :
      law E {ω | atStage T.policy ω T.horizon∈T.accepted ∧
        ¬Good B ε (T.output (atStage T.policy ω T.horizon)).1 (T.output (atStage T.policy ω T.horizon)).2} ≤ ENNReal.ofReal (δ/2) := by
    have h := ENNReal.ofReal_le_ofReal (T.risk B E).2
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have ok := RenewalRule.correct T.policy T.accepted T.measurable_accepted T.output T.measurable_output T.positive accept bad
  refine ⟨_,ok,fun B E => ?_⟩
  exact (RenewalRule.cost T.policy T.accepted T.measurable_accepted T.output T.measurable_output T.positive E (accept B E)).trans
    ((mul_le_mul_left' budget 2).trans_eq (mul_assoc ..).symm)

/-- A single unknown-board rule solves every unrestricted rectangular game.
Its worst expected query cost grows additively with the confidence budget. -/
theorem minimax_confidence_upper {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    minimax n m c ε δ ≤ (2*ENNReal.ofReal confidenceEpisodeFactor)*
      (minimax n m c ε (1/10)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)) := by
  obtain ⟨P,ok,price⟩ := confidence_procedure (n:=n) (m:=m) hc he hd small
  exact (iInf_le _ ⟨P,ok⟩).trans (iSup_le fun B => iSup_le fun E => price B E)

/-- Universal lower and upper constants for every positive tolerance and
sub-Gaussian variance proxy, every rectangular game with at least two
actions on each side, and every error probability up to one tenth. -/
theorem minimax_confidence_decomposition {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    let target := minimax n m c ε (1/10)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)
    target ≤ (1+8*ENNReal.ofReal extractionConstant)*minimax n m c ε δ ∧
    minimax n m c ε δ ≤ (2*ENNReal.ofReal confidenceEpisodeFactor)*target :=
  ⟨minimax_confidence_lower hc he hd small,minimax_confidence_upper hc he hd small⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
