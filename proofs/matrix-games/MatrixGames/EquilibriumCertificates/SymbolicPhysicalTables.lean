import MatrixGames.EquilibriumCertificates.VariableCenterCircuits
import MatrixGames.EquilibriumCertificates.OrderedRingVariableBlocks

/-! # Executable ordered-ring formulas for a table at variable payoff and center -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel Set
open scoped ENNReal
variable {n m : ℕ} {V : Type}

structure GridSpec where
  noise : ℚ
  mesh : ℚ
  window : Finset ℤ
  width : ℚ
  radius : ℚ
  precision : ℚ
  confidence : ℚ
  fallback : ℕ
  horizon : ℕ
  reports : ℕ

structure GridSpec.Valid (g : GridSpec) : Prop where
  noise_pos : 0<g.noise
  mesh_pos : 0<g.mesh
  width_pos : 0<g.width
  radius_pos : 0<g.radius

abbrev GridSpec.Coords (g : GridSpec) (n m : ℕ) := Parameters n m g.window g.reports g.horizon
abbrev GridSpec.Tree (g : GridSpec) (n m : ℕ) := Public (Cell n m) g.window n m g.reports g.horizon
abbrev BoardNames (n m : ℕ) (V : Type) := Cell n m→V
abbrev evalBoard (B : BoardNames n m V) (x : V→ℝ) := fun i j => x (B (i,j))

noncomputable def GridSpec.encoder (g : GridSpec) (ok : g.Valid) (o : Cell n m→ℝ) :=
  gridEncoder g.window o (g.width:ℝ) (g.radius:ℝ) (Rat.cast_pos.mpr ok.radius_pos)

def GridSpec.safe (g : GridSpec) (ok : g.Valid) (T : g.Tree n m) (o : Cell n m→ℝ) :=
  physicalGood T (g.encoder ok o) ok.noise_pos ok.mesh_pos g.precision g.confidence

noncomputable def GridSpec.bill (g : GridSpec) (ok : g.Valid) (T : g.Tree n m) (o : Cell n m→ℝ) (B : Fin n→Fin m→ℝ) :=
  physicalPrice T (g.encoder ok o) ok.noise_pos ok.mesh_pos B g.precision g.fallback

def GridSpec.validCode (g : GridSpec) (P : g.Coords n m→V) := wellFormed (fun a => variableAt (P a))

def GridSpec.safeCode (g : GridSpec) (P : g.Coords n m→V) (o : BoardNames n m V) : BlockFormula V :=
  .all (Cell n m) (.atom (freeRisk g.window (fun a => variableAt (.inr (P a))) (fun a => variableAt (.inr (o a)))
    (fun i j => variableAt (.inl (i,j))) g.width g.radius g.precision g.confidence g.noise g.mesh))

def GridSpec.billCode (g : GridSpec) (P : g.Coords n m→V) (o B : BoardNames n m V) (u : Circuit V) : Formula V :=
  allOf ((enumeration (Cell n m→NetMember g.noise g.mesh)).map fun d => compare
    (freeCost g.window (fun a => variableAt (P a)) d (fun a => variableAt (o a))
      (fun i j => variableAt (B (i,j))) g.width g.radius g.precision g.fallback) u)

theorem GridSpec.safeCode_iff (g : GridSpec) (ok : g.Valid) (T : g.Tree n m) (P : g.Coords n m→V)
    (o : BoardNames n m V) (x : V→ℝ) (pol : ∀ a,x (P a)=coordinates T a) :
    (g.safeCode P o).holds x ↔ g.safe ok T (fun a => x (o a)) := by
  constructor
  · intro all B
    have e := freeRisk_iff (Sum.elim (fun a : Cell n m => B a.1 a.2) x) ok.noise_pos ok.mesh_pos g.window T
      (fun a => variableAt (.inr (P a))) (fun a => variableAt (.inr (o a))) (fun i j => variableAt (.inl (i,j)))
      ok.width_pos ok.radius_pos g.precision g.confidence pol
    exact e.mp (all (fun a => B a.1 a.2))
  · intro safe b
    exact (freeRisk_iff (Sum.elim b x) ok.noise_pos ok.mesh_pos g.window T (fun v => variableAt (.inr (P v)))
      (fun a => variableAt (.inr (o a))) (fun i j => variableAt (.inl (i,j))) ok.width_pos ok.radius_pos
      g.precision g.confidence pol).mpr (safe (fun i j => b (i,j)))

theorem GridSpec.billCode_iff (g : GridSpec) (ok : g.Valid) (T : g.Tree n m) (P : g.Coords n m→V)
    (o B : BoardNames n m V) (u : Circuit V) (x : V→ℝ) (pol : ∀ a,x (P a)=coordinates T a) (un : 0≤u.eval x) :
    (g.billCode P o B u).holds x ↔ g.bill ok T (fun a => x (o a)) (evalBoard B x)≤ENNReal.ofReal (u.eval x) := by
  simp only [billCode,allOf_holds,List.forall_mem_map,mem_enumeration,true_implies,compare_holds,bill,physicalPrice,iSup_le_iff,
    ENNReal.ofReal_le_ofReal_iff un]
  apply forall_congr';intro d
  rw [freeCost_eval x ok.noise_pos ok.mesh_pos g.window T (fun v => variableAt (P v)) d
    (fun a => variableAt (o a)) (fun i j => variableAt (B (i,j))) ok.width_pos ok.radius_pos g.precision g.fallback pol]
  rfl

/-- The price threshold, the target board and every cell's grid origin are all
free real variables. The global error test retains an independent universal board. -/
def GridSpec.feasibleCode (g : GridSpec) (o B : BoardNames n m V) (price : V) : BlockFormula V :=
  .ex (g.Coords n m) (.conj (.atom (g.validCode Sum.inl)) (.conj
    (g.safeCode Sum.inl (fun a => .inr (o a))) (.atom
      (g.billCode Sum.inl (fun a => .inr (o a)) (fun a => .inr (B a)) (variableAt (.inr price))))))

set_option maxHeartbeats 1500000 in
theorem GridSpec.feasibleCode_iff (g : GridSpec) (ok : g.Valid) (o B : BoardNames n m V) (u : V) (x : V→ℝ)
    (un : 0≤x u) : (g.feasibleCode o B u).holds x ↔
      ∃ T : g.Tree n m,g.safe ok T (fun a => x (o a)) ∧ g.bill ok T (fun a => x (o a)) (evalBoard B x)≤ENNReal.ofReal (x u) := by
  constructor
  · rintro ⟨e,formed,safe,cost⟩
    have good : valid e := (wellFormed_holds _ _).mp formed
    let T := decode e good
    have same (v : g.Coords n m) : Sum.elim e x (Sum.inl v)=coordinates T v := (congrFun (coordinates_decode e good) v).symm
    exact ⟨T,(g.safeCode_iff ok T Sum.inl (fun a => .inr (o a)) (Sum.elim e x) same).mp safe,
      (g.billCode_iff ok T Sum.inl (fun a => .inr (o a)) (fun a => .inr (B a)) (variableAt (.inr u)) (Sum.elim e x) same un).mp cost⟩
  · rintro ⟨T,safe,cost⟩
    let x' := Sum.elim (coordinates T) x
    exact ⟨coordinates T,(wellFormed_holds _ x').mpr (valid_coordinates T),
      (g.safeCode_iff ok T Sum.inl (fun a => .inr (o a)) x' (fun _ => rfl)).mpr safe,
      (g.billCode_iff ok T Sum.inl (fun a => .inr (o a)) (fun a => .inr (B a)) (variableAt (.inr u)) x' (fun _ => rfl) un).mpr cost⟩

end GameUniqueness.EquilibriumCertificates.OrderedRing
