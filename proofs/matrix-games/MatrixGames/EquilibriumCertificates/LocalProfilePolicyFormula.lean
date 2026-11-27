import MatrixGames.EquilibriumCertificates.LocalDenominatorCuts

/-! # The ordered-ring feasibility fiber for a local competitive learner -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel LocalProfile
open scoped ENNReal
variable {n m : ℕ} {V : Type}

def nearCode (o B : BoardNames n m V) (radius : ℚ) : Formula V :=
  allOf ((enumeration (Cell n m)).map fun a => Formula.conj
    (compare (difference (variableAt (B a)) (variableAt (o a))) (scalar radius))
    (compare (difference (variableAt (o a)) (variableAt (B a))) (scalar radius)))

theorem nearCode_iff (o B : BoardNames n m V) (radius : ℚ) (x : V→ℝ) :
    (nearCode o B radius).holds x ↔ near (x ∘ o) radius (evalBoard B x) := by
  simp only [nearCode,allOf_holds,List.forall_mem_map,mem_enumeration,true_implies,Formula.holds,compare_holds,
    eval_scalar,difference,variableAt,Circuit.eval,Term.eval]
  apply forall_congr';intro i;rw [abs_le];change _↔-↑radius≤x (B i)-x (o i) ∧ x (B i)-x (o i)≤↑radius
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by linarith,by linarith⟩

def fixedPolicyCode (g k : GridSpec) (P : g.Coords n m→V) (o : BoardNames n m V) (a : V) (radius s : ℚ) : BlockFormula V :=
  .conj (.atom (g.validCode P)) (.conj (g.safeCode P o) (.all (Cell n m)
    (.imp (.atom (nearCode (Sum.inr ∘ o) Sum.inl radius))
      (denominatorCode g k (Sum.inr ∘ P) (Sum.inr ∘ o) Sum.inl (.inr a) s))))

noncomputable def fitsCenter (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (T : g.Tree n m)
    (o : Cell n m→ℝ) (a radius s : ℝ) : Prop :=
  g.safe og T o ∧ ∀ B : Fin n→Fin m→ℝ, near o radius B → g.bill og T o B≤
    ENNReal.ofReal a*(k.optimum ok B+ENNReal.ofReal s)

set_option maxHeartbeats 800000 in
theorem fixedPolicyCode_iff (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (T : g.Tree n m)
    (P : g.Coords n m→V) (o : BoardNames n m V) (a : V) (radius s : ℚ) (sn : 0≤s) (x : V→ℝ)
    (ap : 0<x a) (pol : ∀ v,x (P v)=coordinates T v) :
    (fixedPolicyCode g k P o a radius s).holds x ↔ fitsCenter g k og ok T (x ∘ o) (x a) radius s := by
  have formed : (g.validCode P).holds x := (wellFormed_holds _ _).mpr ((funext pol).symm ▸ valid_coordinates T)
  change ((g.validCode P).holds x ∧ (g.safeCode P o).holds x ∧ ∀ w : Cell n m→ℝ, _ → _) ↔ _
  unfold fitsCenter
  rw [and_iff_right formed,g.safeCode_iff og T P o x pol]
  apply and_congr_right;intro _
  constructor
  · intro all B nearB
    let w (c : Cell n m) := B c.1 c.2
    exact (denominatorCode_iff g k og ok T (Sum.inr ∘ P) (Sum.inr ∘ o) Sum.inl (.inr a) sn (Sum.elim w x) ap pol).mp
      (all w ((nearCode_iff (Sum.inr ∘ o) Sum.inl radius (Sum.elim w x)).mpr nearB))
  · intro all w inBox
    exact (denominatorCode_iff g k og ok T (Sum.inr ∘ P) (Sum.inr ∘ o) Sum.inl (.inr a) sn (Sum.elim w x) ap pol).mpr
      (all (fun i j => w (i,j)) ((nearCode_iff (Sum.inr ∘ o) Sum.inl radius (Sum.elim w x)).mp inBox))

def centerCode (g k : GridSpec) (o : BoardNames n m V) (a : V) (radius s : ℚ) : BlockFormula V :=
  .ex (g.Coords n m) (fixedPolicyCode g k Sum.inl (Sum.inr ∘ o) (.inr a) radius s)

theorem centerCode_iff (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (o : BoardNames n m V)
    (a : V) (radius s : ℚ) (sn : 0≤s) (x : V→ℝ) (ap : 0<x a) :
    (centerCode g k o a radius s).holds x ↔ ∃ T : g.Tree n m,fitsCenter g k og ok T (x ∘ o) (x a) radius s := by
  constructor
  · rintro ⟨e,h⟩
    have formed : valid e := (wellFormed_holds (fun v => variableAt (Sum.inl v)) (Sum.elim e x)).mp h.1
    let T := decode e formed
    exact ⟨T,(fixedPolicyCode_iff g k og ok T Sum.inl (Sum.inr ∘ o) (.inr a) radius s sn
      (Sum.elim e x) ap (fun v => (congrFun (coordinates_decode e formed) v).symm)).mp h⟩
  · rintro ⟨T,h⟩
    exact ⟨coordinates T,(fixedPolicyCode_iff g k og ok T Sum.inl (Sum.inr ∘ o) (.inr a) radius s sn
      (Sum.elim (coordinates T) x) ap (fun _ => rfl)).mpr h⟩

end GameUniqueness.EquilibriumCertificates.OrderedRing
