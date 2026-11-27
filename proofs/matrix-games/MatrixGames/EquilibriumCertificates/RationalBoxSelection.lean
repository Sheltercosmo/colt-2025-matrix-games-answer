import MatrixGames.EquilibriumCertificates.OrderedRingCircuits
import Mathlib.Topology.Order.Compact

/-! # Rational bisection selects a witness of a closed finite-dimensional problem

The procedure chooses the first feasible dyadic subcube in a fixed finite
enumeration. Each reported coordinate is rational. A single exact feasible
point belongs to all retained cubes and satisfies every reported error bound.
-/
namespace GameUniqueness.EquilibriumCertificates.BoxSelection
open Set OrderedRing
variable {V : Type*} [Fintype V] [Encodable V]
local instance : DecidableEq V := Encodable.decidableEqOfEncodable _

structure Box (V : Type*) where
  origin : V→ℚ
  width : ℚ

def region (b : Box V) : Set (V→ℝ) :=
  Icc (fun i => (b.origin i:ℝ)) (fun i => (b.origin i:ℝ)+(b.width:ℝ))

def child (b : Box V) (s : V→Bool) : Box V :=
  ⟨fun i => b.origin i + if s i then b.width/2 else 0,b.width/2⟩

def selected (can : Box V→Bool) (b : Box V) : V→Bool :=
  ((enumeration (V→Bool)).find? (fun s => can (child b s))).getD (fun _ => false)

def refineBox (can : Box V→Bool) (b : Box V) := child b (selected can b)

def chain (can : Box V→Bool) (start : Box V) : ℕ→Box V
  | 0 => start
  | j+1 => refineBox can (chain can start j)

def initial (k : ℕ) : Box V := ⟨fun _ => -(2:ℚ)^k,2^(k+1)⟩

def read (can : Box V→Bool) (k j : ℕ) : V→ℚ :=
  (chain can (initial k) (j+(k+1))).origin

omit [Fintype V] [Encodable V] in
theorem child_subset (b : Box V) (wp : 0≤b.width) (s : V→Bool) : region (child b s)⊆region b := by
  intro x h
  have wp' : (0:ℝ)≤b.width := by exact_mod_cast wp
  obtain ⟨lo,hi⟩ := h
  constructor <;> intro i <;> have l := lo i <;> have u := hi i <;>
    cases k : s i <;> simp [child,k] at l u ⊢ <;> linarith

omit [Fintype V] [Encodable V] in
theorem covers (b : Box V) {x : V→ℝ} (h : x∈region b) : ∃ s : V→Bool, x∈region (child b s) := by
  classical
  let s (i : V) := decide ((b.origin i:ℝ)+(b.width:ℝ)/2≤x i)
  refine ⟨s,?_,?_⟩ <;> intro i <;> obtain ⟨l,u⟩ := h <;> specialize l i <;> specialize u i <;> dsimp only at l u <;>
    by_cases h' : (b.origin i:ℝ)+(b.width:ℝ)/2≤x i <;>
    simp [s,h',child] <;> linarith

theorem refine_valid (can : Box V→Bool) {S : Set (V→ℝ)}
    (test : ∀ b, can b=true ↔ (S∩region b).Nonempty) (b : Box V) (yes : (S∩region b).Nonempty) :
    (S∩region (refineBox can b)).Nonempty := by
  obtain ⟨x,hx,hb⟩ := yes
  obtain ⟨s,hs⟩ := covers b hb
  let testSide (a : V→Bool) := can (child b a)
  have fit : ((enumeration (V→Bool)).find? testSide).isSome :=
    List.find?_isSome.mpr ⟨s,mem_enumeration s,(test _).2 ⟨x,hx,hs⟩⟩
  cases h : (enumeration (V→Bool)).find? testSide with
  | none => simp [h] at fit
  | some a =>
    have choice : selected can b=a := by change ((enumeration (V→Bool)).find? testSide).getD _=a; simp [h]
    unfold refineBox; rw [choice]; exact (test _).mp (show testSide a from List.find?_some h)

theorem chain_width (can : Box V→Bool) (b : Box V) (j : ℕ) :
    (chain can b j).width=b.width/2^j := by
  induction j with
  | zero => simp [chain]
  | succ j ih => change (chain can b j).width/2=_; rw [ih,pow_succ]; ring

theorem select_witness (can : Box V→Bool) {S : Set (V→ℝ)} (closed : IsClosed S)
    (test : ∀ b, can b=true ↔ (S∩region b).Nonempty) (k : ℕ)
    (present : (S∩region (initial k)).Nonempty) :
    ∃ x∈S,∀ j i, |(read can k j i:ℝ)-x i|≤(2:ℝ)⁻¹^j := by
  let b := chain can (initial k)
  have wp (j) : 0≤(b j).width := by dsimp [b]; rw [chain_width]; dsimp [initial]; positivity
  have reach (j) : (S∩region (b j)).Nonempty := by
    induction j with
    | zero => exact present
    | succ j ih => exact refine_valid can test (b j) ih
  have nested (j) : S∩region (b (j+1))⊆S∩region (b j) := inter_subset_inter_right _ (child_subset _ (wp j) _)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ nested reach
    (isCompact_Icc.inter_left closed) (fun j => closed.inter isClosed_Icc)
  have always (j) : x∈S∩region (b j) := mem_iInter.mp hx j
  refine ⟨x,(always 0).1,fun j i => ?_⟩
  let z := j+(k+1)
  have l := (always z).2.1 i
  have u := (always z).2.2 i
  have w : ((b z).width:ℝ)=(2:ℝ)⁻¹^j := by
    dsimp [b]; rw [chain_width]; simp [initial,z,pow_add,div_eq_mul_inv]; field_simp; ring
  change (b z).origin i≤x i at l
  change x i≤((b z).origin i:ℝ)+(b z).width at u
  change |((b z).origin i:ℝ)-x i|≤_
  rw [abs_of_nonpos (sub_nonpos.mpr l)]; linarith

end GameUniqueness.EquilibriumCertificates.BoxSelection

