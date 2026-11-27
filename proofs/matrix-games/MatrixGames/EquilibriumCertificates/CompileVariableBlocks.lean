import MatrixGames.EquilibriumCertificates.QuantifiedPolicyInputs
import MatrixGames.EquilibriumCertificates.OrderedRingVariableBlocks

/-! # Executable compilation of named variable blocks to a closed real-decision problem -/

namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE
open OrderedRing (BlockFormula)

def pushed {V I : Type} [Fintype I] [Encodable I] (idx : V→ℕ) : I⊕V→ℕ :=
  Sum.elim (fun i => (Encodable.fintypeEquivFin i).val) (fun v => Fintype.card I+idx v)

def compileBlocks : {V : Type}→BlockFormula V→(V→ℕ)→Formula
  | _,.atom f,idx => encode idx f
  | _,.conj a b,idx => both (compileBlocks a idx) (compileBlocks b idx)
  | _,.imp a b,idx => .imp (compileBlocks a idx) (compileBlocks b idx)
  | _,@BlockFormula.all _ I _ _ p,idx => allBlock (Fintype.card I) (compileBlocks p (pushed idx))
  | _,@BlockFormula.ex _ I _ _ p,idx => existsBlock (Fintype.card I) (compileBlocks p (pushed idx))

private theorem env_pushed {V I : Type} [Fintype I] [Encodable I] (idx : V→ℕ) (e : ℕ→ℝ)
    (w : Fin (Fintype.card I)→ℝ) : (fun v : I⊕V => extend w e (pushed idx v)) =
    Sum.elim (fun i => w (Encodable.fintypeEquivFin i)) (fun v => e (idx v)) := by
  funext v; cases v with
  | inl i => exact extend_idx w e _
  | inr i => exact extend_shift w e _

theorem compileBlocks_iff {V : Type} (F : BlockFormula V) (idx : V→ℕ) (e : ℕ→ℝ) :
    (compileBlocks F idx).Holds e ↔ F.holds (fun v => e (idx v)) := by
  induction F generalizing e with
  | atom f => exact encode_iff .. 
  | conj a b ih jh => exact (both_iff ..).trans (and_congr (ih ..) (jh ..))
  | imp a b ih jh => exact imp_congr (ih ..) (jh ..)
  | all I p ih =>
    rw [compileBlocks,allBlock_iff]
    simp only [ih,env_pushed,BlockFormula.holds]
    constructor
    · intro h w
      let w' := fun i : Fin (Fintype.card I) => w (Encodable.fintypeEquivFin.symm i)
      simpa [w'] using h w'
    · intro h w;exact h _
  | ex I p ih =>
    rw [compileBlocks,existsBlock_iff]
    simp only [ih,env_pushed,BlockFormula.holds]
    constructor
    · rintro ⟨w,h⟩;exact ⟨_,h⟩
    · rintro ⟨w,h⟩
      exact ⟨fun i => w (Encodable.fintypeEquivFin.symm i),by simpa using h⟩

def decideBlocks (f : BlockFormula Empty) : Bool := decideFormula (compileBlocks f Empty.elim)

theorem decideBlocks_iff (f : BlockFormula Empty) : decideBlocks f=true ↔ f.holds Empty.elim := by
  refine (decideFormula_correct _).trans ((compileBlocks_iff f Empty.elim _).trans ?_)
  rw [show (fun _ : Empty => (0:ℝ))=Empty.elim from funext fun i => Empty.elim i]

end GameUniqueness.EquilibriumCertificates.RealElimination
