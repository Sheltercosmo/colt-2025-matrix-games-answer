import MatrixGames.EquilibriumCertificates.OrderedRingCircuits

/-! # Finite named blocks of bound real variables in nested ordered-ring queries -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open scoped Classical
/-- The indices of each quantifier block are finitely enumerable. Formulas
compile to ordinary one-variable quantifiers; free names remain explicit. -/
inductive BlockFormula : Type→Type 1
  | atom {V : Type} (f : Formula V) : BlockFormula V
  | conj {V : Type} (p q : BlockFormula V) : BlockFormula V
  | imp {V : Type} (p q : BlockFormula V) : BlockFormula V
  | all {V : Type} (I : Type) [Fintype I] [Encodable I] (p : BlockFormula (I⊕V)) : BlockFormula V
  | ex {V : Type} (I : Type) [Fintype I] [Encodable I] (p : BlockFormula (I⊕V)) : BlockFormula V

def BlockFormula.holds : {V : Type}→BlockFormula V→(V→ℝ)→Prop
  | _,.atom f,x => f.holds x
  | _,.conj a b,x => a.holds x ∧ b.holds x
  | _,.imp a b,x => a.holds x → b.holds x
  | _,@BlockFormula.all _ I _ _ p,x => ∀ v : I→ℝ,p.holds (Sum.elim v x)
  | _,@BlockFormula.ex _ I _ _ p,x => ∃ v : I→ℝ,p.holds (Sum.elim v x)

end GameUniqueness.EquilibriumCertificates.OrderedRing
