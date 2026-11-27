import MatrixGames.EquilibriumCertificates.PositivePseudoDivision

/-! # Recognizing closed integer coefficients before symbolic branching -/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE

def constantTerm : Term→Option ℤ
  | .var _ => none
  | .const z => some z
  | .add a b => return (←constantTerm a)+(←constantTerm b)
  | .mul a b => return (←constantTerm a)*(←constantTerm b)
  | .neg a => (constantTerm a).map Neg.neg

theorem constantTerm_sound (e : ℕ→ℝ) (a : Term) (z : ℤ) (h : constantTerm a=some z) :
    a.eval e=(z:ℝ) := by
  induction a generalizing z with
  | var => simp [constantTerm] at h
  | const => obtain rfl := Option.some.inj h; rfl
  | neg a ih =>
    cases ha : constantTerm a with
    | none => simp [constantTerm,ha] at h
    | some u => simp [constantTerm,ha] at h; subst z; simp [Term.eval,ih _ ha]
  | add a b ih jh =>
    cases ha : constantTerm a <;> cases hb : constantTerm b <;> simp [constantTerm,ha,hb] at h
    subst z; simp [Term.eval,ih _ ha,jh _ hb]
  | mul a b ih jh =>
    cases ha : constantTerm a <;> cases hb : constantTerm b <;> simp [constantTerm,ha,hb] at h
    subst z; simp [Term.eval,ih _ ha,jh _ hb]

end GameUniqueness.EquilibriumCertificates.RealElimination
