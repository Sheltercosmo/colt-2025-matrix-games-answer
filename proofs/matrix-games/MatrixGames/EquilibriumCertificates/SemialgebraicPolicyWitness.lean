import MatrixGames.EquilibriumCertificates.CompileVariableBlocks
import MatrixGames.EquilibriumCertificates.ClosedSemialgebraicCores
import MatrixGames.EquilibriumCertificates.RationalBoxSelection
import Mathlib.Data.Nat.Find

/-! # Executable Cauchy witnesses for real-policy feasibility

After quantifier elimination, a search over compact rational cores finds an
initial box. All box tests use the verified ordered-ring decision procedure.
This works for noncompact feasible sets and strict inequalities as well.
-/
namespace GameUniqueness.EquilibriumCertificates.PolicyWitness
open OrderedRing RealElimination BoxSelection Set
namespace RCF
abbrev Term := LeanEval.ProgramVerification.RealClosedFieldQE.Term
abbrev Formula := LeanEval.ProgramVerification.RealClosedFieldQE.Formula
end RCF

variable (V : Type) [Fintype V] [Encodable V]
private def idx (i : V) := (Encodable.fintypeEquivFin i).val
private def atIndex (x : V→ℝ) (i : ℕ) : ℝ :=
  if h : i<Fintype.card V then x (Encodable.fintypeEquivFin.symm ⟨i,h⟩) else 0

def unbindTerm : RCF.Term→Term V
  | .var i => if h : i<Fintype.card V then .var (Encodable.fintypeEquivFin.symm ⟨i,h⟩) else .rational 0
  | .const k => .rational (k:ℚ)
  | .add a b => .add (unbindTerm a) (unbindTerm b)
  | .mul a b => .mul (unbindTerm a) (unbindTerm b)
  | .neg a => .neg (unbindTerm a)

def unbind : RCF.Formula→Formula V
  | .eq a b => .conj (.le (unbindTerm V a) (unbindTerm V b)) (.le (unbindTerm V b) (unbindTerm V a))
  | .lt a b => .neg (.le (unbindTerm V b) (unbindTerm V a))
  | .fals => .neg .verum
  | .imp f g => .disj (.neg (unbind f)) (unbind g)
  | .all _ => .neg .verum

private theorem unbindTerm_iff (x : V→ℝ) (a : RCF.Term) :
    (unbindTerm V a).eval x=a.eval (atIndex V x) := by
  induction a with
  | var i => by_cases h : i<Fintype.card V <;> simp [unbindTerm,atIndex,h,Term.eval,LeanEval.ProgramVerification.RealClosedFieldQE.Term.eval]
  | _ => simp_all [unbindTerm,Term.eval,LeanEval.ProgramVerification.RealClosedFieldQE.Term.eval]

private theorem unbind_iff (x : V→ℝ) (f : RCF.Formula) (q : f.IsQF) :
    (unbind V f).holds x ↔ f.Holds (atIndex V x) := by
  classical
  induction f with
  | all _ => exact False.elim q
  | eq a b => simp [unbind,Formula.holds,unbindTerm_iff,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds,le_antisymm_iff]
  | lt a b => simp [unbind,Formula.holds,unbindTerm_iff,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds]
  | fals => simp [unbind,Formula.holds,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds]
  | imp a b ih jh => simp [unbind,Formula.holds,ih q.1,jh q.2,LeanEval.ProgramVerification.RealClosedFieldQE.Formula.Holds,imp_iff_not_or]

def projected (f : BlockFormula V) : Formula V := unbind V (eliminate (compileBlocks f (idx V)))

theorem projected_iff (f : BlockFormula V) (x : V→ℝ) : (projected V f).holds x↔f.holds x := by
  rw [projected,unbind_iff _ _ _ (eliminate_qf _),eliminate_iff,compileBlocks_iff]
  have hit : (fun v => atIndex V x (idx V v))=x := by funext v; simp [idx,atIndex]
  rw [hit]

def existsAssignment (φ : Formula V) : Bool :=
  decideFormula (existsBlock (Fintype.card V) (encode (idx V) φ))

theorem existsAssignment_iff (φ : Formula V) : existsAssignment V φ=true ↔ ∃ x : V→ℝ,φ.holds x := by
  rw [existsAssignment,decideFormula_correct,existsBlock_iff]
  simp only [encode_iff]
  constructor
  · rintro ⟨w,hw⟩; exact ⟨_,hw⟩
  · rintro ⟨x,hx⟩; refine ⟨fun i => x (Encodable.fintypeEquivFin.symm i),?_⟩
    simpa only [idx,extend_idx,Equiv.symm_apply_apply] using hx

def inBox (b : Box V) : Formula V := allOf ((enumeration V).map (fun i =>
  .conj (.le (.rational (b.origin i)) (.var i)) (.le (.var i) (.rational (b.origin i+b.width)))))

theorem inBox_iff (b : Box V) (x : V→ℝ) : (inBox V b).holds x ↔ x∈region b := by
  simp only [inBox,allOf_holds,List.forall_mem_map,mem_enumeration,forall_const,Formula.holds,Term.eval,Rat.cast_add]
  exact forall_and

def testBox (φ : Formula V) (k : ℕ) (b : Box V) : Bool :=
  existsAssignment V (.conj (closedCore (1/((k:ℚ)+1)) φ true) (inBox V b))

theorem testBox_iff (φ : Formula V) (k : ℕ) (b : Box V) : testBox V φ k b=true ↔
    ({x | (closedCore (1/((k:ℚ)+1)) φ true).holds x} ∩ region b).Nonempty := by
  rw [testBox,existsAssignment_iff]; exact exists_congr (fun x => and_congr_right (fun _ => inBox_iff V b x))

theorem searchable (φ : Formula V) (ok : ∃ x,φ.holds x) :
    ∃ k : ℕ,testBox V φ k (initial k)=true := by
  classical
  obtain ⟨x,hx⟩ := ok
  obtain ⟨t,tp,openAt⟩ := closed_core_complete φ x
  let M := Finset.univ.sup (fun i : V => ⌈|x i|⌉₊)
  let k := max ⌈1/t⌉₊ M
  have lo : 1/t≤(k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left ..))
  have margin : 1/((k:ℝ)+1)≤t := (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_le_iff₀ tp).mp lo])
  have rp : 0<(1/((k:ℚ)+1)) := by positivity
  have g := ((openAt _ rp (by simpa using margin)).1).mpr hx
  refine ⟨k,(testBox_iff V φ k _).mpr ⟨x,g,?_,?_⟩⟩
  all_goals
    intro i
    have p : ⌈|x i|⌉₊≤M := Finset.le_sup (f:=fun i => ⌈|x i|⌉₊) (Finset.mem_univ i)
    have q : |x i|≤(k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (p.trans (le_max_right ..)))
    have y : (k:ℝ)≤(2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
    have both := abs_le.mp (q.trans y)
    simp [initial,pow_succ]; linarith [both.1,both.2]

/-- Coordinates of a real witness to the supplied formula, with error at most
two to the power minus the requested index. The existence proof is erased. -/
def approximation (f : BlockFormula V) (ok : ∃ x,f.holds x) (j : ℕ) : V→ℚ :=
  let φ := projected V f
  let k := Nat.find (searchable V φ (ok.imp fun x h => (projected_iff V f x).mpr h))
  read (testBox V φ k) k j

theorem approximation_correct (f : BlockFormula V) (ok : ∃ x,f.holds x) :
    ∃ x : V→ℝ, f.holds x ∧ ∀ j i, |(approximation V f ok j i:ℝ)-x i|≤(2:ℝ)⁻¹^j := by
  let φ := projected V f
  have existsCore := searchable V φ (ok.imp fun x h => (projected_iff V f x).mpr h)
  let k := Nat.find existsCore
  have found := (testBox_iff V φ k (initial k)).mp (Nat.find_spec existsCore)
  obtain ⟨x,mem,bounds⟩ := select_witness (testBox V φ k) (closed_core _ φ true) (testBox_iff V φ k) k found
  exact ⟨x,(projected_iff V f x).mp ((closed_core_sound _ (by positivity) φ x).1 mem),bounds⟩

/-- A total program. The zero vector is returned when the input formula is infeasible. -/
def coordinatesAt (f : BlockFormula V) (j : ℕ) : V→ℚ :=
  if h : existsAssignment V (projected V f)=true then
    approximation V f (((existsAssignment_iff V _).mp h).imp (fun x hx => (projected_iff V f x).mp hx)) j
  else fun _ => 0

theorem coordinatesAt_correct (f : BlockFormula V) (ok : ∃ x,f.holds x) :
    ∃ x : V→ℝ, f.holds x ∧ ∀ j i, |(coordinatesAt V f j i:ℝ)-x i|≤(2:ℝ)⁻¹^j := by
  have h := (existsAssignment_iff V _).mpr (ok.imp fun x hx => (projected_iff V f x).mpr hx)
  simpa only [coordinatesAt,dif_pos h] using approximation_correct V f ok

end GameUniqueness.EquilibriumCertificates.PolicyWitness

