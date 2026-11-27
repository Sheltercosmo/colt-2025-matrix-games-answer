import MatrixGames.EquilibriumCertificates.ClosedRealArithmetic
import MatrixGames.EquilibriumCertificates.OrderedRingFeasibility

/-! # Compiling rational finite-block policy formulas to real arithmetic -/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE

variable {V : Type}

def encodeTerm (idx : V→ℕ) : OrderedRing.Term V → Term×ℕ
  | .rational q => (.const q.num,q.den)
  | .var v => (.var (idx v),1)
  | .add a b =>
    let (u,d) := encodeTerm idx a
    let (v,f) := encodeTerm idx b
    (.add (.mul (.const f) u) (.mul (.const d) v),d*f)
  | .mul a b =>
    let (u,d) := encodeTerm idx a
    let (v,f) := encodeTerm idx b
    (.mul u v,d*f)
  | .neg a =>
    let (u,d) := encodeTerm idx a
    (.neg u,d)

theorem encoded_term (e : ℕ→ℝ) (idx : V→ℕ) (a : OrderedRing.Term V) :
    0<(encodeTerm idx a).2 ∧ (encodeTerm idx a).1.eval e=
      a.eval (fun v => e (idx v))*(encodeTerm idx a).2 := by
  induction a with
  | rational q =>
    refine ⟨q.den_pos,?_⟩
    change (q.num:ℝ)=(q:ℝ)*q.den
    rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]
  | var v => simp [encodeTerm,Term.eval,OrderedRing.Term.eval]
  | neg a ih => simp only [encodeTerm,Term.eval,OrderedRing.Term.eval,ih.2,neg_mul]; exact ⟨ih.1,trivial⟩
  | add a b ih jh =>
    refine ⟨Nat.mul_pos ih.1 jh.1,?_⟩
    simp only [encodeTerm,Term.eval,OrderedRing.Term.eval,ih.2,jh.2,Nat.cast_mul,Int.cast_natCast]; ring
  | mul a b ih jh =>
    refine ⟨Nat.mul_pos ih.1 jh.1,?_⟩
    simp only [encodeTerm,Term.eval,OrderedRing.Term.eval,ih.2,jh.2,Nat.cast_mul]; ring

def encode (idx : V→ℕ) : OrderedRing.Formula V→Formula
  | .verum => .not .fals
  | .le a b =>
    let (u,d) := encodeTerm idx a
    let (v,f) := encodeTerm idx b
    (Formula.lt (.mul (.const d) v) (.mul (.const f) u)).not
  | .conj p q => both (encode idx p) (encode idx q)
  | .disj p q => either (encode idx p) (encode idx q)
  | .neg p => (encode idx p).not

theorem encode_iff (e : ℕ→ℝ) (idx : V→ℕ) (f : OrderedRing.Formula V) :
    (encode idx f).Holds e ↔ f.holds (fun v => e (idx v)) := by
  induction f with
  | verum => simp [encode,Formula.Holds,Formula.not,OrderedRing.Formula.holds]
  | le a b =>
    have ha := encoded_term e idx a
    have hb := encoded_term e idx b
    simp only [encode,Formula.not,Formula.Holds,Term.eval,Int.cast_natCast,not_lt,OrderedRing.Formula.holds,ha.2,hb.2]
    let d : ℝ := (encodeTerm idx a).2
    let g : ℝ := (encodeTerm idx b).2
    have dp : 0<d := by dsimp [d]; exact_mod_cast ha.1
    have gp : 0<g := by dsimp [g]; exact_mod_cast hb.1
    let x := a.eval (fun v => e (idx v))
    let y := b.eval (fun v => e (idx v))
    change (¬ d*(y*g)<g*(x*d)) ↔ x≤y
    rw [not_lt]
    rw [show g*(x*d)=x*(g*d) by ring,show d*(y*g)=y*(g*d) by ring,mul_le_mul_right (mul_pos gp dp)]
  | conj p q ih jh => simp [encode,OrderedRing.Formula.holds,ih,jh]
  | disj p q ih jh => simp [encode,OrderedRing.Formula.holds,ih,jh]
  | neg p ih => simp [encode,OrderedRing.Formula.holds,Formula.not,Formula.Holds,ih]

def extend : {k : ℕ}→(Fin k→ℝ)→(ℕ→ℝ)→ℕ→ℝ
  | 0,_,e => e
  | k+1,v,e => cons (v 0) (extend (k:=k) (Fin.tail v) e)

theorem extend_idx {k : ℕ} (v : Fin k→ℝ) (e : ℕ→ℝ) (i : Fin k) : extend v e i=v i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (Fin.tail v) j

theorem extend_shift {k : ℕ} (v : Fin k→ℝ) (e : ℕ→ℝ) (i : ℕ) : extend v e (k+i)=e i := by
  induction k with
  | zero => simp [extend]
  | succ k ih => rw [Nat.succ_add]; exact ih (Fin.tail v)

def allBlock : ℕ→Formula→Formula
  | 0,f => f
  | k+1,f => allBlock k (.all f)

def existsBlock : ℕ→Formula→Formula
  | 0,f => f
  | k+1,f => existsBlock k (.ex f)

theorem allBlock_iff (k : ℕ) (f : Formula) (e : ℕ→ℝ) :
    (allBlock k f).Holds e ↔ ∀ v : Fin k→ℝ, f.Holds (extend v e) := by
  induction k generalizing f with
  | zero => exact ⟨fun h _ => h,fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [allBlock,ih]
    constructor
    · exact fun h v => h (Fin.tail v) (v 0)
    · intro h w x
      have val := h (Fin.cons x w)
      simpa only [extend,Fin.cons_zero,Fin.tail_cons] using val

theorem existsBlock_iff (k : ℕ) (f : Formula) (e : ℕ→ℝ) :
    (existsBlock k f).Holds e ↔ ∃ v : Fin k→ℝ, f.Holds (extend v e) := by
  classical
  induction k generalizing f with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    have ex (a : ℕ→ℝ) : f.ex.Holds a ↔ ∃ x : ℝ,f.Holds (cons x a) := by simp [Formula.ex,Formula.not,Formula.Holds]
    rw [existsBlock,ih]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨x,h⟩ := (ex _).mp hw
      exact ⟨Fin.cons x w,by simpa only [extend,Fin.cons_zero,Fin.tail_cons] using h⟩
    · rintro ⟨v,h⟩
      exact ⟨Fin.tail v,(ex _).mpr ⟨v 0,h⟩⟩

def compileSentence (s : OrderedRing.Sentence) : Formula :=
  existsBlock s.existential (allBlock s.universal (encode (Sum.elim (fun i : Fin s.existential => s.universal+i) Fin.val) s.body))

theorem compileSentence_correct (s : OrderedRing.Sentence) (e : ℕ→ℝ) :
    (compileSentence s).Holds e ↔ s.TrueInReal := by
  unfold compileSentence OrderedRing.Sentence.TrueInReal
  rw [existsBlock_iff]
  apply exists_congr
  intro x
  rw [allBlock_iff]
  apply forall_congr'
  intro y
  rw [encode_iff]
  have same : (fun v : Fin s.existential ⊕ Fin s.universal =>
      extend y (extend x e) (Sum.elim (fun i : Fin s.existential => s.universal+i) Fin.val v))=Sum.elim x y := by
    funext v
    cases v with
    | inl j => exact (extend_shift ..).trans (extend_idx x e j)
    | inr j => exact extend_idx .. 
  rw [same]

def solveSentence (s : OrderedRing.Sentence) : Bool := decideFormula (compileSentence s)

theorem solveSentence_correct (s : OrderedRing.Sentence) : solveSentence s=true ↔ s.TrueInReal :=
  (decideFormula_correct _).trans (compileSentence_correct ..)

end GameUniqueness.EquilibriumCertificates.RealElimination
