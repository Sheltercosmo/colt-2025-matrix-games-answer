import MatrixGames.EquilibriumCertificates.EffectiveQuantifierElimination

/-! # A Boolean decision procedure for real ordered-ring sentences -/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE

def evalInteger : Term→ℤ
  | .var _ => 0
  | .const z => z
  | .add a b => evalInteger a+evalInteger b
  | .mul a b => evalInteger a*evalInteger b
  | .neg a => -evalInteger a

theorem evalInteger_correct (t : Term) : (evalInteger t : ℝ)=t.eval (fun _ => 0) := by
  induction t <;> simp_all [evalInteger,Term.eval]

def testClosed : Formula→Bool
  | .lt a b => decide (evalInteger a<evalInteger b)
  | .eq a b => decide (evalInteger a=evalInteger b)
  | .fals => false
  | .imp f g => !(testClosed f) || testClosed g
  | .all _ => false

theorem testClosed_correct (φ : Formula) (qf : φ.IsQF) : testClosed φ=true ↔ φ.Holds (fun _ => 0) := by
  induction φ with
  | lt a b =>
    simp only [testClosed,decide_eq_true_eq,Formula.Holds,←evalInteger_correct]
    exact_mod_cast Iff.rfl
  | eq a b =>
    simp only [testClosed,decide_eq_true_eq,Formula.Holds,←evalInteger_correct]
    exact_mod_cast Iff.rfl
  | fals => simp [testClosed,Formula.Holds]
  | imp f g ih jh =>
    have l := ih qf.1
    have r := jh qf.2
    change (!testClosed f || testClosed g)=true ↔ _
    cases hf : testClosed f <;> cases hg : testClosed g <;> simp_all [Formula.Holds]
  | all f => exact False.elim qf

/-- Free coordinates are set to zero. In particular, the input may be a
closed sentence with any number and alternation of real quantifiers. -/
def decideFormula (φ : Formula) : Bool := testClosed (eliminate φ)

theorem decideFormula_correct (φ : Formula) : decideFormula φ=true ↔ φ.Holds (fun _ => 0) :=
  (testClosed_correct _ (eliminate_qf φ)).trans (eliminate_iff φ _)

end GameUniqueness.EquilibriumCertificates.RealElimination
