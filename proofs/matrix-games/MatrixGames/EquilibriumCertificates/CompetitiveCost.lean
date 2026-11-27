import MatrixGames.EquilibriumCertificates.AdaptiveExperiment

/-! # Competitive query cost across unknown matrices -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section

/-- The worst ratio of a single procedure's query count to the pointwise
benchmark, taking the worst admissible noise law on each named board. -/
def ruleRatio {n m : ℕ} (P : Rule n m) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨆ A : Fin n → Fin m → ℝ, (⨆ E : CellLaws A c, expected P E) / pointwise A c ε δ

/-- The unrestricted, fixed-confidence competitive ratio. -/
def competitive (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ P : {P : Rule n m // globallyCorrect P c ε δ}, ruleRatio P.1 c ε δ

theorem competitive_le {n m : ℕ} {P : Rule n m} {c : ℝ≥0} {ε δ : ℝ}
    (h : globallyCorrect P c ε δ) : competitive n m c ε δ ≤ ruleRatio P c ε δ :=
  iInf_le (fun Q : {Q : Rule n m // globallyCorrect Q c ε δ} => ruleRatio Q.1 c ε δ) ⟨P,h⟩

theorem named_ratio_le {n m : ℕ} (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (c : ℝ≥0) (ε δ : ℝ) :
    (⨆ E : CellLaws A c, expected P E) / pointwise A c ε δ ≤ ruleRatio P c ε δ :=
  le_iSup (fun B : Fin n → Fin m → ℝ => (⨆ E : CellLaws B c, expected P E) / pointwise B c ε δ) A

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

