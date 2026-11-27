import MatrixGames.EquilibriumCertificates.SymbolicPhysicalTables
import MatrixGames.EquilibriumCertificates.ImmediateFallbackTable

/-! # Comparing a local table to a free-board pointwise denominator -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel Set Finset
open scoped ENNReal
variable {n m : ℕ} {V : Type}

noncomputable def GridSpec.optimum (g : GridSpec) (ok : g.Valid) (B : Fin n→Fin m→ℝ) :=
  physicalValue (g.encoder ok (fun a => B a.1 a.2)) ok.noise_pos ok.mesh_pos B g.precision g.confidence
    g.fallback g.horizon g.reports

theorem GridSpec.bill_finite (g : GridSpec) (ok : g.Valid) (T : g.Tree n m) (o : Cell n m→ℝ) (B : Fin n→Fin m→ℝ) :
    g.bill ok T o B≠⊤ := by
  let I := Cell n m→NetMember g.noise g.mesh
  cases isEmpty_or_nonempty I with
  | inl h => letI := h; exact (by simp [GridSpec.bill,physicalPrice] : g.bill ok T o B≠⊤)
  | inr h =>
    letI := h
    let cost (i : I) := ENNReal.ofReal (observableCost T (channel (g.encoder ok o) (netOracle B ok.noise_pos ok.mesh_pos i)) g.precision g.fallback)
    obtain ⟨i,eq⟩ := exists_eq_ciSup_of_finite (f:=cost)
    exact eq.symm.trans_ne ENNReal.ofReal_ne_top

private theorem weighted_infimum {I : Type*} (v : I→ℝ≥0∞) (vf : ∀ i,v i≠⊤)
    (x : ℝ≥0∞) {a : ℝ} (ap : 0<a) {s : ℝ} (sn : 0≤s) :
    x≤ENNReal.ofReal a*((⨅ i,v i)+ENNReal.ofReal s) ↔
      ∀ u : ℝ,0≤u → (∃ i,v i≤ENNReal.ofReal u) → x≤ENNReal.ofReal (a*(u+s)) := by
  have an := ap.le
  rw [ENNReal.iInf_add,ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr ap).ne' ENNReal.ofReal_ne_top,le_iInf_iff]
  constructor
  · rintro all u un ⟨i,le⟩
    rw [ENNReal.ofReal_mul an,ENNReal.ofReal_add un sn]
    exact (all i).trans (mul_le_mul_left' (add_le_add_right le _) _)
  · intro all i
    have h := all (v i).toReal ENNReal.toReal_nonneg ⟨i,(ENNReal.ofReal_toReal (vf i)).ge⟩
    rwa [ENNReal.ofReal_mul an,ENNReal.ofReal_add ENNReal.toReal_nonneg sn,ENNReal.ofReal_toReal (vf i)] at h

def denominatorCode (g k : GridSpec) (P : g.Coords n m→V) (o B : BoardNames n m V) (a : V) (s : ℚ) : BlockFormula V :=
  let u : Unit⊕V := .inl ()
  let name := fun v : V => Sum.inr (α:=Unit) v
  .all Unit (.imp (.conj (.atom (compare (scalar 0) (variableAt u))) (k.feasibleCode (name ∘ B) (name ∘ B) u))
    (.atom (g.billCode (name ∘ P) (name ∘ o) (name ∘ B) (.mul (variableAt (.inr a)) (.add (variableAt u) (scalar s))))))

set_option maxHeartbeats 1200000 in
theorem denominatorCode_iff (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (T : g.Tree n m) (P : g.Coords n m→V)
    (o B : BoardNames n m V) (a : V) {s : ℚ} (sn : 0≤s) (x : V→ℝ) (ap : 0<x a) (pol : ∀ v,x (P v)=coordinates T v) :
    (denominatorCode g k P o B a s).holds x ↔ g.bill og T (x ∘ o) (evalBoard B x)≤
      ENNReal.ofReal (x a)*(k.optimum ok (evalBoard B x)+ENNReal.ofReal (s:ℝ)) := by
  let A := evalBoard B x
  let obs := fun i : Cell n m => A i.1 i.2
  let S := {T : k.Tree n m // k.safe ok T obs}
  let v := fun T : S => k.bill ok T.val obs A
  have zero : 0≤(s:ℝ) := Rat.cast_nonneg.mpr sn
  change _ ↔ g.bill og T (x ∘ o) A≤ENNReal.ofReal (x a)*((⨅ i,v i)+ENNReal.ofReal (s:ℝ))
  rw [weighted_infimum v (fun i => k.bill_finite ok i.val obs A) _ ap zero]
  let up := fun z : V => Sum.inr (α:=Unit) z
  have iff (w : Unit→ℝ) (n : 0≤w ()) :
      ((k.feasibleCode (up ∘ B) (up ∘ B) (.inl ())).holds (Sum.elim w x) ↔ ∃ i : S,v i≤ENNReal.ofReal (w ())) := by
    rw [k.feasibleCode_iff ok (up ∘ B) (up ∘ B) (.inl ()) (Sum.elim w x) n]
    exact ⟨fun ⟨T,h,d⟩ => ⟨⟨T,h⟩,d⟩,fun ⟨T,h⟩ => ⟨T.val,T.property,h⟩⟩
  have test (w : Unit→ℝ) (un : 0≤w ()) :
      (g.billCode (up ∘ P) (up ∘ o) (up ∘ B) (.mul (variableAt (.inr a)) (.add (variableAt (.inl ())) (scalar s)))).holds (Sum.elim w x) ↔
        g.bill og T (x ∘ o) A≤ENNReal.ofReal ((x a)*(w ()+(s:ℝ))) :=
    g.billCode_iff og T _ _ _ _ (Sum.elim w x) pol (mul_nonneg ap.le (add_nonneg un zero))
  constructor
  · intro all u un feasible
    let w := fun _ : Unit => u
    exact (test w un).mp (all w ⟨(compare_holds ..).mpr (by simpa [eval_scalar,variableAt,Circuit.eval,Term.eval,w] using un),(iff w un).mpr feasible⟩)
  · intro all w h
    have un : 0≤w () := by simpa [eval_scalar,variableAt,Circuit.eval,Term.eval] using (compare_holds ..).mp h.1
    exact (test w un).mpr (all (w ()) un ((iff w un).mp h.2))

end GameUniqueness.EquilibriumCertificates.OrderedRing
