import MatrixGames.EquilibriumCertificates.CompileVariableBlocks
import MatrixGames.EquilibriumCertificates.EquilibriumRegretCircuit
import MatrixGames.EquilibriumCertificates.MatrixGameLatticeValue

/-! # Testing simultaneous feasibility of equilibrium reports -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment RealElimination
namespace RealSyntax
open LeanEval.ProgramVerification.RealClosedFieldQE

def termCircuit : LeanEval.ProgramVerification.RealClosedFieldQE.Term→Circuit ℕ
  | .var i => variableAt i
  | .const k => scalar k
  | .add a b => (termCircuit a).add (termCircuit b)
  | .mul a b => (termCircuit a).mul (termCircuit b)
  | .neg a => (termCircuit a).neg

@[simp] theorem term_value (e : ℕ→ℝ) (t : LeanEval.ProgramVerification.RealClosedFieldQE.Term) :
    (termCircuit t).eval e=t.eval e := by
  induction t <;> simp_all [termCircuit,Circuit.eval,LeanEval.ProgramVerification.RealClosedFieldQE.Term.eval]

def truthCircuit : LeanEval.ProgramVerification.RealClosedFieldQE.Formula→Circuit ℕ
  | .fals => scalar 0
  | .lt a b => difference (scalar 1) (leBit (termCircuit b) (termCircuit a))
  | .eq a b => eqBit (termCircuit a) (termCircuit b)
  | .imp p q => chooseBit (truthCircuit p) (truthCircuit q) (scalar 1)
  | .all _ => scalar 0

open Classical in
theorem truth_value (e : ℕ→ℝ) (f : LeanEval.ProgramVerification.RealClosedFieldQE.Formula) (qf : f.IsQF) :
    (truthCircuit f).eval e=if f.Holds e then 1 else 0 := by
  induction f with
  | fals => simp [truthCircuit,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds]
  | eq a b => simp [truthCircuit,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds]
  | lt a b =>
    simp only [truthCircuit,difference,Circuit.eval,eval_scalar,eval_leBit,term_value,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds]
    by_cases h : a.eval e<b.eval e <;> simp [h,not_le_of_gt,le_of_not_gt]
  | imp f g ih jh =>
    simp only [truthCircuit,chooseBit,difference,Circuit.eval,eval_scalar,ih qf.1,jh qf.2,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds]
    by_cases hf : f.Holds e <;> by_cases hg : g.Holds e <;> simp [hf,hg]
  | all _ => exact False.elim qf

end RealSyntax

def blockBit (F : BlockFormula ℕ) : Circuit ℕ := RealSyntax.truthCircuit (eliminate (compileBlocks F id))

open Classical in
theorem blockBit_value (e : ℕ→ℝ) (F : BlockFormula ℕ) : (blockBit F).eval e=if F.holds e then 1 else 0 := by
  simp only [blockBit,RealSyntax.truth_value e _ (eliminate_qf _),eliminate_iff,compileBlocks_iff,id_eq]

variable {I : Type} [Fintype I] [Encodable I] [DecidableEq I] {n m : ℕ}

def commonQuery (B : I→Fin n→Fin m→ℕ) (ε : ℚ) (S : Finset I) : BlockFormula ℕ :=
  let p := fun i : Fin n => variableAt (Sum.inl (Sum.inl i) : (Fin n⊕Fin m)⊕ℕ)
  let q := fun j : Fin m => variableAt (Sum.inl (Sum.inr j) : (Fin n⊕Fin m)⊕ℕ)
  let acc (i : I) := goodBit (fun a b => variableAt (Sum.inr (B i a b))) (scalar ε) p q
  .ex (Fin n⊕Fin m) (.atom (.conj (compare (scalar 1) (strategyBit p))
    (.conj (compare (scalar 1) (strategyBit q))
      (allOf ((enumeration I).map (fun i => if i∈S then compare (scalar 1) (acc i) else .verum))))))

theorem commonQuery_iff (e : ℕ→ℝ) (B : I→Fin n→Fin m→ℕ) (ε : ℚ) (S : Finset I) :
    (commonQuery B ε S).holds e ↔ ∃ o : SimplexReport n m,∀ i∈S,Good (fun a b => e (B i a b)) (ε:ℝ) o.1.val o.2.val := by
  classical
  have one (p : Prop) : (1:ℝ)≤(if p then 1 else 0) ↔ p := by by_cases h : p <;> simp [h]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hp,hq,hs⟩ := hw
    simp only [compare_holds,eval_strategyBit,eval_var,eval_scalar,Rat.cast_one,Sum.elim_inl,one] at hp hq
    refine ⟨⟨⟨_,hp⟩,⟨_,hq⟩⟩,?_⟩
    intro i hi
    obtain all := (allOf_holds _ _).mp hs
    have a := all _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    simpa only [if_pos hi,compare_holds,eval_goodBit,eval_var,Sum.elim_inr,Sum.elim_inl,eval_scalar,Rat.cast_one,one] using a
  · rintro ⟨o,ok⟩
    let w := Sum.elim o.1.val o.2.val
    refine ⟨w,?_,?_,?_⟩
    · simpa only [compare_holds,eval_strategyBit,eval_var,Sum.elim_inl,w,eval_scalar,Rat.cast_one,one] using o.1.property
    · simpa only [compare_holds,eval_strategyBit,eval_var,Sum.elim_inl,Sum.elim_inr,w,eval_scalar,Rat.cast_one,one] using o.2.property
    · apply (allOf_holds _ _).mpr
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      by_cases hi : i∈S
      · simpa only [if_pos hi,compare_holds,eval_goodBit,eval_var,Sum.elim_inr,Sum.elim_inl,w,eval_scalar,Rat.cast_one,one] using ok i hi
      · simp [hi,Formula.holds]

end GameUniqueness.EquilibriumCertificates.OrderedRing
