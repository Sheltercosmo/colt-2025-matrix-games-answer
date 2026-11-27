import MatrixGames.EquilibriumCertificates.QuantifiedPolicyInputs
import MatrixGames.EquilibriumCertificates.CauchyCostAlgorithm

/-! # Certified computation of the operational pointwise query cost

These two programs use the verified real-arithmetic decision procedure.
The only matrix information used by the second program is a rational
Cauchy name. The output encloses the infimum in the original adaptive
sampling model with arbitrary admissible sub-Gaussian observation laws.
-/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel AdaptiveExperiment.OracleBudget BlockContrast RealElimination
open scoped ENNReal
variable {n m : ℕ}

def rationalCostInterval (A : Fin n→Fin m→ℚ) (η ε δ ρ : ℚ) : ℚ×ℚ :=
  pointwiseBracket solveSentence A η ε δ ρ

def realCostInterval (read : ℕ→Fin n→Fin m→ℚ) (η ε δ ρ : ℚ) : ℚ×ℚ :=
  cauchyBracket solveSentence read η ε δ ρ

theorem rational_cost_interval [NeZero n] [NeZero m] (A : Fin n→Fin m→ℚ) {η ε δ ρ : ℚ}
    (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (ap : 0<ρ) :
    let interval := rationalCostInterval A η ε δ ρ
    let T := pointwise (fun i j => (A i j:ℝ)) (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    (interval.1:ℝ)≤T.toReal ∧ T.toReal≤(interval.2:ℝ) ∧ interval.2-interval.1≤ρ ∧ T≠⊤ :=
  pointwise_bracket_correct solveSentence solveSentence_correct A yp ep dp ap

theorem real_cost_interval [NeZero n] [NeZero m] {A : Fin n→Fin m→ℝ} (input : CauchyBoard A)
    {η ε δ ρ : ℚ} (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (ap : 0<ρ) :
    let interval := realCostInterval input.read η ε δ ρ
    let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    (interval.1:ℝ)≤T.toReal ∧ T.toReal≤(interval.2:ℝ) ∧ interval.2-interval.1≤ρ ∧ T≠⊤ :=
  cauchy_bracket_correct solveSentence solveSentence_correct input yp ep dp ap

end GameUniqueness.EquilibriumCertificates.OrderedRing
