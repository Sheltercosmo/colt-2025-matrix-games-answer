import MatrixGames.EquilibriumCertificates.WorstPointwiseCost

/-! # The confidence contribution to minimax matrix-game learning -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}

theorem minimax_antitone_confidence (n m : ℕ) (c : ℝ≥0) (ε : ℝ) : Antitone (minimax n m c ε) := by
  intro δ β order
  apply le_iInf; intro P
  have ok : globallyCorrect P.1 c ε β := fun A E => ⟨(P.property A E).1,
    (P.property A E).2.trans (ENNReal.ofReal_le_ofReal order)⟩
  exact iInf_le (fun Q : {Q : Rule n m // globallyCorrect Q c ε β} =>
    ⨆ (A : Fin n → Fin m → ℝ) (E : CellLaws A c),expected Q.1 E) ⟨P.1,ok⟩

/-- The statistically necessary price of confidence adds to the ordinary
constant-confidence minimax cost on all rectangular games. -/
theorem minimax_confidence_lower [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    minimax n m c ε (1/10)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2) ≤
      (1+8*ENNReal.ofReal extractionConstant)*minimax n m c ε δ := by
  have base := minimax_antitone_confidence n m c ε small
  have flat := (flat_statistical_cost (n:=n) (m:=m) hc he hd small).trans
    (mul_le_mul_left' (pointwise_le_minimax _ c ε δ) _)
  rw [add_mul,one_mul]
  exact add_le_add base flat

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

