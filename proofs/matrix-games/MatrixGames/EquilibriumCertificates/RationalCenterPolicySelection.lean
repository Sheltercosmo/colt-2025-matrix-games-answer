import MatrixGames.EquilibriumCertificates.LocalProfilePolicyFormula

/-! # An integer-center decision fiber with only policy coordinates free -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment Set
variable {n m : ℕ} {V I : Type} [Fintype I] [Encodable I]

def prescribed (v : I→V) (b : I→ℚ) : Formula V :=
  allOf ((enumeration I).map fun i => .conj (compare (variableAt (v i)) (scalar (b i))) (compare (scalar (b i)) (variableAt (v i))))

theorem prescribed_iff (v : I→V) (b : I→ℚ) (x : V→ℝ) : (prescribed v b).holds x ↔ ∀ i,x (v i)=(b i:ℝ) := by
  simp [prescribed,Formula.holds,variableAt,Circuit.eval,Term.eval,le_antisymm_iff]

def fixedCenterPolicy (g k : GridSpec) (o : Cell n m→ℚ) (a radius s : ℚ) : BlockFormula (g.Coords n m) :=
  .ex (Cell n m⊕Unit) (.conj (.atom (prescribed Sum.inl (Sum.elim o (fun _ => a))))
    (fixedPolicyCode g k Sum.inr (fun i => .inl (.inl i)) (.inl (.inr ())) radius s))

set_option maxHeartbeats 1000000 in
theorem fixedCenterPolicy_iff (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (o : Cell n m→ℚ) (a radius s : ℚ)
    (ap : 0<a) (sn : 0≤s) (x : g.Coords n m→ℝ) :
    (fixedCenterPolicy g k o a radius s).holds x ↔ ∃ T : g.Tree n m,coordinates T=x ∧
      fitsCenter g k og ok T (fun i => (o i:ℝ)) a radius s := by
  let w (i : Cell n m⊕Unit) : ℝ := ((Sum.elim o (fun _ => a) i:ℚ):ℝ)
  let b : BoardNames n m ((Cell n m⊕Unit)⊕g.Coords n m) := fun i => .inl (.inl i)
  let u : (Cell n m⊕Unit)⊕g.Coords n m := .inl (.inr ())
  have aw : 0<w (.inr ()) := Rat.cast_pos.mpr ap
  constructor
  · rintro ⟨v,pin,h⟩
    have eq : v=w := funext ((prescribed_iff _ _ (Sum.elim v x)).mp pin)
    subst v
    have formed : valid x := (wellFormed_holds (fun i => variableAt (Sum.inr i)) (Sum.elim w x)).mp h.1
    let T := decode x formed
    have same := coordinates_decode x formed
    exact ⟨T,same,(fixedPolicyCode_iff g k og ok T Sum.inr b u
      radius s sn (Sum.elim w x) aw (fun i => (congrFun same i).symm)).mp h⟩
  · rintro ⟨T,eq,fit⟩
    refine ⟨w,(prescribed_iff _ _ (Sum.elim w x)).mpr (fun _ => rfl),?_⟩
    exact (fixedPolicyCode_iff g k og ok T Sum.inr b u
      radius s sn (Sum.elim w x) aw (fun i => (congrFun eq i).symm)).mpr fit

end GameUniqueness.EquilibriumCertificates.OrderedRing
