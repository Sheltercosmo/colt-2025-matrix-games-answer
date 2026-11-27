import MatrixGames.EquilibriumCertificates.EquilibriumRegretCircuit
import MatrixGames.EquilibriumCertificates.FiniteTableEvaluation

/-! Finite real coordinates for public behavioral policies and their simplex constraints. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment ReportLottery Finset
open scoped BigOperators
variable {Q Y V : Type*} {n m N H : ℕ}

universe u v

def Address (Q : Type u) (Y : Type v) : ℕ → Type (max u v)
  | 0 => PUnit
  | k+1 => Option ((Q×Y) × Address Q Y k)

instance addressDecidableEq [DecidableEq Q] [DecidableEq Y] : (k : ℕ) → DecidableEq (Address Q Y k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k+1 => letI : DecidableEq (Address Q Y k) := addressDecidableEq k; inferInstanceAs (DecidableEq (Option ((Q×Y)×Address Q Y k)))
instance addressFintype [Fintype Q] [Fintype Y] : (k : ℕ) → Fintype (Address Q Y k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => letI : Fintype (Address Q Y k) := addressFintype k; inferInstanceAs (Fintype (Option ((Q×Y)×Address Q Y k)))
instance addressEncodable [Encodable Q] [Encodable Y] : (k : ℕ) → Encodable (Address Q Y k)
  | 0 => inferInstanceAs (Encodable PUnit)
  | k+1 => letI : Encodable (Address Q Y k) := addressEncodable k; inferInstanceAs (Encodable (Option ((Q×Y)×Address Q Y k)))

abbrev Field (Q : Type*) (n m N : ℕ) := Kind Q ⊕ (Fin N × Action n m)
abbrev Variables (Q Y : Type*) (n m N H : ℕ) := Address Q Y H × Field Q n m N

def valid [Fintype Q] (x : Variables Q Y n m N H → ℝ) :=
  ∀ a, (∀ k, 0≤x (a,.inl k)) ∧ (∑ k,x (a,.inl k))=1

def wellFormed [Fintype Q] [Fintype Y] [Encodable Q] [Encodable Y]
    (v : Variables Q Y n m N H → Circuit V) : Formula V :=
  allOf ((enumeration (Address Q Y H)).map fun a =>
    let total := sumArray fun k : Kind Q => v (a,.inl k)
    .conj (allOf ((enumeration (Kind Q)).map fun k => compare (scalar 0) (v (a,.inl k))))
      (.conj (compare total (scalar 1)) (compare (scalar 1) total)))

theorem wellFormed_holds [Fintype Q] [Fintype Y] [Encodable Q] [Encodable Y]
    (v : Variables Q Y n m N H → Circuit V) (z : V→ℝ) :
    (wellFormed v).holds z ↔ valid (fun i => (v i).eval z) := by
  simp only [wellFormed,allOf_holds,List.forall_mem_map,mem_enumeration,true_implies,Formula.holds,
    compare_holds,eval_scalar,Rat.cast_zero,Rat.cast_one,eval_sumArray,valid,le_antisymm_iff]

def rootNode : {k : ℕ} → Tree V Q Y k → V
  | _,.leaf a => a
  | _,.step a _ => a

def nodeAt : {k : ℕ} → Tree V Q Y k → Address Q Y k → V
  | _,.leaf d,_ => d
  | _,.step d _,none => d
  | _,.step _ kids,some (a,j) => nodeAt (kids a.1 a.2) j

def coordinates [Fintype Q] (T : Public Q Y n m N H) (v : Variables Q Y n m N H) : ℝ :=
  match v.2 with
  | .inl k => (nodeAt T v.1).lottery.mass k
  | .inr (j,.inl i) => ((nodeAt T v.1).report j).1 i
  | .inr (j,.inr i) => ((nodeAt T v.1).report j).2 i

theorem valid_coordinates [Fintype Q] (T : Public Q Y n m N H) : valid (coordinates T) :=
  fun a => ⟨(nodeAt T a).lottery.nonneg,(nodeAt T a).lottery.total⟩

def tabulate : {k : ℕ} → (Address Q Y k→V) → Tree V Q Y k
  | 0,f => .leaf (f PUnit.unit)
  | k+1,f => .step (f none) (fun q y => tabulate (k:=k) (fun a => f (some ((q,y),a))))

theorem nodeAt_tabulate (f : Address Q Y H→V) (a : Address Q Y H) : nodeAt (tabulate f) a=f a := by
  induction H with
  | zero => rfl
  | succ k ih =>
    rcases a with _|⟨⟨q,y⟩,j⟩
    · rfl
    · exact ih _ _

def decode [Fintype Q] (x : Variables Q Y n m N H → ℝ) (h : valid x) : Public Q Y n m N H :=
  tabulate fun a => ⟨⟨fun k => x (a,.inl k),(h a).1,(h a).2⟩,
    fun j => (fun i => x (a,.inr (j,.inl i)), fun i => x (a,.inr (j,.inr i)))⟩

theorem coordinates_decode [Fintype Q] (x : Variables Q Y n m N H → ℝ) (h : valid x) : coordinates (decode x h) = x := by
  funext v; rcases v with ⟨a,k⟩
  rcases k with k|⟨j,i|i⟩ <;> simp [coordinates,decode,nodeAt_tabulate]

end GameUniqueness.EquilibriumCertificates.OrderedRing
