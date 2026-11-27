import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic

/-! Executable elimination of piecewise polynomial gates into ordered-ring formulas. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Finset
variable {V I : Type*}

/-- Polynomial terms in the language of ordered rings with named rational coefficients. -/
inductive Term (V : Type*) where
  | rational : ℚ → Term V
  | var : V → Term V
  | add : Term V → Term V → Term V
  | mul : Term V → Term V → Term V
  | neg : Term V → Term V
deriving Repr

def Term.eval (x : V→ℝ) : Term V → ℝ
  | .rational r => r
  | .var v => x v
  | .add f g => f.eval x + g.eval x
  | .mul f g => f.eval x * g.eval x
  | .neg f => -f.eval x

/-- A quantifier-free ordered-ring formula. -/
inductive Formula (V : Type*) where
  | verum : Formula V
  | le : Term V → Term V → Formula V
  | conj : Formula V → Formula V → Formula V
  | disj : Formula V → Formula V → Formula V
  | neg : Formula V → Formula V
deriving Repr

def Formula.holds (x : V→ℝ) : Formula V → Prop
  | .verum => True
  | .le f g => f.eval x ≤ g.eval x
  | .conj f g => f.holds x ∧ g.holds x
  | .disj f g => f.holds x ∨ g.holds x
  | .neg f => ¬f.holds x

def anyOf : List (Formula V) → Formula V := List.foldr .disj (.neg .verum)
def allOf : List (Formula V) → Formula V := List.foldr .conj .verum

@[simp] theorem anyOf_holds (x : V→ℝ) (l : List (Formula V)) : (anyOf l).holds x ↔ ∃ a∈l,a.holds x := by
  induction l with
  | nil => simp [anyOf,Formula.holds]
  | cons a l ih => simpa only [anyOf,List.foldr_cons,Formula.holds,List.mem_cons,exists_prop,exists_eq_or_imp] using (or_congr Iff.rfl ih)

@[simp] theorem allOf_holds (x : V→ℝ) (l : List (Formula V)) : (allOf l).holds x ↔ ∀ a∈l,a.holds x := by
  induction l with
  | nil => simp [allOf,Formula.holds]
  | cons a l ih => simpa only [allOf,List.foldr_cons,Formula.holds,List.forall_mem_cons] using (and_congr Iff.rfl ih)

/-- A finite arithmetic circuit. The test gate produces a zero-one output. -/
inductive Circuit (V : Type*) where
  | input : Term V → Circuit V
  | add : Circuit V → Circuit V → Circuit V
  | mul : Circuit V → Circuit V → Circuit V
  | neg : Circuit V → Circuit V
  | nonpos : Circuit V → Circuit V
deriving Repr

noncomputable def Circuit.eval (x : V→ℝ) : Circuit V → ℝ
  | .input a => a.eval x
  | .add f g => f.eval x + g.eval x
  | .mul f g => f.eval x * g.eval x
  | .neg f => -f.eval x
  | .nonpos f => if f.eval x ≤ 0 then 1 else 0

def scalar (r : ℚ) : Circuit V := .input (.rational r)
def variableAt (v : V) : Circuit V := .input (.var v)
def difference (f g : Circuit V) : Circuit V := .add f (.neg g)
def leBit (f g : Circuit V) := (difference f g).nonpos

@[simp] theorem eval_leBit (x : V→ℝ) (f g : Circuit V) :
    (leBit f g).eval x = if f.eval x ≤ g.eval x then 1 else 0 := by
  simp [leBit,difference,Circuit.eval,←sub_eq_add_neg]

abbrev Piece (V : Type*) := Formula V × Term V

def pairs {A B C : Type*} (a : List A) (b : List B) (f : A→B→C) : List C :=
  a.flatMap fun u => b.map (f u)

theorem mem_pairs {A B C : Type*} (a : List A) (b : List B) (f : A→B→C) (z : C) :
    z∈pairs a b f ↔ ∃ i∈a, ∃ j∈b, f i j=z := by simp [pairs]

def joint (op : Term V → Term V → Term V) (a b : Piece V) : Piece V :=
  (.conj a.1 b.1,op a.2 b.2)

def pieces : Circuit V → List (Piece V)
  | .input a => [(.verum,a)]
  | .add a b => pairs (pieces a) (pieces b) (joint .add)
  | .mul a b => pairs (pieces a) (pieces b) (joint .mul)
  | .neg a => (pieces a).map fun p => (p.1,.neg p.2)
  | .nonpos a => (pieces a).flatMap fun p =>
      let test := Formula.le p.2 (.rational 0)
      [(.conj p.1 test,.rational 1),(.conj p.1 (.neg test),.rational 0)]

/-- Every input activates a piece, including points on equality boundaries. -/
theorem pieces_cover (x : V→ℝ) (c : Circuit V) : ∃ p∈pieces c, p.1.holds x := by
  induction c with
  | input a => exact ⟨_,List.mem_singleton_self _, trivial⟩
  | add a b ia ib | mul a b ia ib =>
    obtain ⟨u,hu,ut⟩ := ia; obtain ⟨v,hv,vt⟩ := ib
    exact ⟨_,(mem_pairs ..).mpr ⟨u,hu,v,hv,rfl⟩,ut,vt⟩
  | neg a ih =>
    obtain ⟨u,hu,ut⟩ := ih
    exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,ut⟩
  | nonpos a ih =>
    obtain ⟨u,hu,ut⟩ := ih
    by_cases z : u.2.eval x ≤ 0
    · exact ⟨_,List.mem_flatMap.mpr ⟨u,hu,List.mem_cons_self⟩,ut,by simpa [Formula.holds,Term.eval] using z⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨u,hu,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,ut,by simpa [Formula.holds,Term.eval] using z⟩

theorem pieces_sound (x : V→ℝ) (c : Circuit V) : ∀ p∈pieces c, p.1.holds x → p.2.eval x=c.eval x := by
  induction c with
  | input a => intro p hp _; simpa [pieces] using congrArg (fun p : Piece _ => p.2.eval x) (List.mem_singleton.mp hp)
  | add a b ia ib | mul a b ia ib =>
    intro p hp; obtain ⟨u,hu,v,hv,rfl⟩ := (mem_pairs ..).mp hp
    rintro ⟨ug,vg⟩
    simp [joint,Term.eval,Circuit.eval,ia _ hu ug,ib _ hv vg]
  | neg a ih =>
    intro p hp; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    intro gu; simp [Term.eval,Circuit.eval,ih _ hu gu]
  | nonpos a ih =>
    intro p hp
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · rintro ⟨gu,lt⟩
      have s := ih _ hu gu
      change u.2.eval x ≤ (0:ℚ) at lt
      norm_num at lt
      simp [Term.eval,Circuit.eval,←s,lt]
    · rintro ⟨gu,gt⟩
      have s := ih _ hu gu
      change ¬u.2.eval x ≤ (0:ℚ) at gt
      norm_num only [Rat.cast_zero] at gt
      simp [Term.eval,Circuit.eval,←s,gt]

def compare (c d : Circuit V) : Formula V :=
  anyOf (pairs (pieces c) (pieces d) (fun p q => .conj (.conj p.1 q.1) (.le p.2 q.2)))

@[simp] theorem compare_holds (x : V→ℝ) (c d : Circuit V) :
    (compare c d).holds x ↔ c.eval x≤d.eval x := by
  rw [compare,anyOf_holds]
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := (mem_pairs ..).mp hv
    rcases h with ⟨⟨ph,qh⟩,cmp⟩
    exact (pieces_sound x c p hp ph) ▸ (pieces_sound x d q hq qh) ▸ cmp
  · intro le
    obtain ⟨p,hp,ph⟩ := pieces_cover x c; obtain ⟨q,hq,qh⟩ := pieces_cover x d
    refine ⟨_,(mem_pairs ..).mpr ⟨p,hp,q,hq,rfl⟩,⟨ph,qh⟩,?_⟩
    change p.2.eval x ≤ q.2.eval x
    rwa [pieces_sound x c p hp ph,pieces_sound x d q hq qh]

/-- Canonical executable enumeration for finite index types. -/
def enumeration (I : Type*) [Fintype I] [Encodable I] : List I :=
  letI := LinearOrder.lift' Encodable.encode (Encodable.encode_injective (α:=I))
  Finset.univ.sort (·≤·)

@[simp] theorem mem_enumeration [Fintype I] [Encodable I] (i : I) : i∈enumeration I := by
  unfold enumeration; simp

theorem enumeration_nodup (I : Type*) [Fintype I] [Encodable I] : (enumeration I).Nodup := by
  unfold enumeration; exact Finset.sort_nodup _ _

def addList (l : List (Circuit V)) : Circuit V := l.foldr .add (scalar 0)
def mulList (l : List (Circuit V)) : Circuit V := l.foldr .mul (scalar 1)

def sumArray [Fintype I] [Encodable I] (f : I → Circuit V) := addList ((enumeration I).map f)
def prodArray [Fintype I] [Encodable I] (f : I → Circuit V) := mulList ((enumeration I).map f)

@[simp] theorem eval_sumArray [Fintype I] [Encodable I] (x : V→ℝ) (f : I → Circuit V) :
    (sumArray f).eval x = ∑ i,(f i).eval x := by
  classical
  have add (l : List I) : (addList (l.map f)).eval x = (l.map fun i => (f i).eval x).sum := by
    induction l with | nil => simp [addList,scalar,Circuit.eval,Term.eval] | cons i t ih => simpa [addList,Circuit.eval] using congrArg (fun r => (f i).eval x+r) ih
  rw [sumArray,add,←List.sum_toFinset _ (enumeration_nodup I)]
  have eq : (enumeration I).toFinset=univ := by ext i; simp
  rw [eq]

@[simp] theorem eval_prodArray [Fintype I] [Encodable I] (x : V→ℝ) (f : I → Circuit V) :
    (prodArray f).eval x = ∏ i,(f i).eval x := by
  classical
  have mul (l : List I) : (mulList (l.map f)).eval x = (l.map fun i => (f i).eval x).prod := by
    induction l with | nil => simp [mulList,scalar,Circuit.eval,Term.eval] | cons i t ih => simpa [mulList,Circuit.eval] using congrArg (fun r => (f i).eval x*r) ih
  rw [prodArray,mul,←List.prod_toFinset _ (enumeration_nodup I)]
  have eq : (enumeration I).toFinset=univ := by ext i; simp
  rw [eq]
end GameUniqueness.EquilibriumCertificates.OrderedRing
