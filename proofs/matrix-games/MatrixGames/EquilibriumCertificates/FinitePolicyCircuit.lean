import MatrixGames.EquilibriumCertificates.BehavioralTableCoordinates

/-! Arithmetic circuits for finite-table direct risk and expected charge. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel ReportLottery Finset
open scoped BigOperators
variable {V Q Y : Type*} [Fintype Q] [Encodable Q] {n m N H : ℕ}

inductive ProbeCircuit (V : Type*) (n m : ℕ)
  | failure : (Fin n→Fin m→Circuit V) → ProbeCircuit V n m
  | metadata : (ℕ→Bool→Bool) → ProbeCircuit V n m

noncomputable def readProbe (x : V→ℝ) : ProbeCircuit V n m → Probe n m
  | .failure A => .failure fun i j => (A i j).eval x
  | .metadata f => .metadata f

def deferred (t : ℕ) : ProbeCircuit V n m → Circuit V
  | .failure _ => scalar 0
  | .metadata h => scalar (if h t false then 1 else 0)

def reported (L : Field Q n m N → Circuit V) (p : ProbeCircuit V n m) (ε : Circuit V) (t : ℕ) : Circuit V :=
  match p with
  | .failure A => .mul (sumArray fun j : Fin N => errorBit A ε
      (fun i => L (.inr (j,.inl i))) (fun col => L (.inr (j,.inr col)))) (scalar ((N:ℚ)⁻¹))
  | .metadata h => scalar (if h t true then 1 else 0)

def decisionCircuit (L : Field Q n m N → Circuit V) (p : ProbeCircuit V n m) (ε : Circuit V) (t : ℕ)
    (next : Q→Circuit V) := sumArray fun a : Kind Q => Circuit.mul (L (.inl a)) (match a with
      | .inl true => reported L p ε t
      | .inl false => deferred t p
      | .inr q => next q)

def chanceCircuit (p : ProbeCircuit V n m) (ε : Circuit V) (b : Bins Q Y) :
    (k : ℕ) → (Variables Q Y n m N k → Circuit V) → ℕ → Circuit V
  | 0,v,t => decisionCircuit (fun f => v (PUnit.unit,f)) p ε t (fun _ => deferred t p)
  | k+1,v,t => decisionCircuit (fun f => v (none,f)) p ε t (fun q => match b t q with
      | none => deferred (t+1) p
      | some y => chanceCircuit p ε b k (fun s => v (some ((q,y),s.1),s.2)) (t+1))

private theorem eval_deferred (x : V→ℝ) (p : ProbeCircuit V n m) (t : ℕ) (ε : ℝ) :
    (deferred t p).eval x = deferScore (readProbe x p) ε t := by
  cases p with
  | failure A => simp [deferred,readProbe,deferScore,test]
  | metadata h => cases e : h t false <;> simp [deferred,readProbe,deferScore,test,e]

def readField (d : PublicNode Q n m N) : Field Q n m N → ℝ
  | .inl k => d.lottery.mass k
  | .inr (j,.inl i) => (d.report j).1 i
  | .inr (j,.inr i) => (d.report j).2 i

private theorem eval_decision (x : V→ℝ) (d : PublicNode Q n m N) (L : Field Q n m N → Circuit V)
    (hit : ∀ f,(L f).eval x=readField d f) (p : ProbeCircuit V n m) (ε : Circuit V)
    (t : ℕ) (next : Q→Circuit V) :
    (decisionCircuit L p ε t next).eval x = mix d (readProbe x p) (ε.eval x) t (fun q => (next q).eval x) := by
  simp only [decisionCircuit,eval_sumArray,Circuit.eval,hit,readField,mix]
  apply sum_congr rfl
  rintro (b|q) _
  · cases b
    · rw [eval_deferred x p t (ε.eval x)]
    · congr 1
      cases p with
      | failure A =>
        simp only [reported,Circuit.eval,eval_sumArray,eval_errorBit,hit,readField,eval_scalar,Rat.cast_inv,Rat.cast_natCast,readProbe,directScore,empirical,div_eq_mul_inv]
      | metadata h => cases e : h t true <;> simp [reported,readProbe,directScore,e]
  · rfl

theorem eval_chance (x : V→ℝ) (p : ProbeCircuit V n m) (ε : Circuit V) (b : Bins Q Y) :
    ∀ {k} (T : Public Q Y n m N k) (v : Variables Q Y n m N k → Circuit V) (t : ℕ)
    (_ : ∀ f,(v f).eval x=coordinates T f),
    (chanceCircuit p ε b k v t).eval x = probability b (readProbe x p) (ε.eval x) T t := by
  intro k T; induction T with
  | leaf d =>
    intro v t h
    rw [chanceCircuit,eval_decision x d _ (fun f => h (PUnit.unit,f))]
    simp only [probability,eval_deferred x p t (ε.eval x)]
  | step d kids ih =>
    intro v t h
    rw [chanceCircuit,eval_decision x d _ (fun f => h (none,f)),probability]
    congr 1; funext q
    cases e : b t q with
    | none => exact eval_deferred .. 
    | some y => exact ih q y _ _ (fun f => h (some ((q,y),f.1),f.2))

variable [Fintype Y] [Encodable Y]
def riskCircuit (ε : Circuit V) (p : ProbeCircuit V n m)
    (v : Variables (Cell n m) Y n m N H → Circuit V)
    (w : Slots n m H → Option Y → Circuit V) : Circuit V :=
  sumArray fun b : BinTable n m H Y => Circuit.mul (prodArray fun i => w i (b i))
    (chanceCircuit p ε (extend H b) H v 0)

def costCircuit (ε : Circuit V) (U : ℚ) (v : Variables (Cell n m) Y n m N H → Circuit V)
    (w : Slots n m H → Option Y → Circuit V) : Circuit V :=
  sumArray fun b : BinTable n m H Y => Circuit.mul (prodArray fun i => w i (b i))
    (.add (sumArray fun k : Fin (H+1) => Circuit.mul (scalar k.val)
      (chanceCircuit (.metadata (fun t _ => decide (t=k.val))) ε (extend H b) H v 0))
      (.mul (scalar U) (chanceCircuit (.metadata (fun _ direct => !direct)) ε (extend H b) H v 0)))

variable [MeasurableSpace Y] [MeasurableSingletonClass (Option Y)]

theorem eval_riskCircuit (x : V→ℝ) (ε : Circuit V) (p : ProbeCircuit V n m)
    (T : Public (Cell n m) Y n m N H) (v : Variables (Cell n m) Y n m N H → Circuit V)
    (w : Slots n m H → Option Y → Circuit V) (ν : Slots n m H → MeasureTheory.Measure (Option Y))
    (hv : ∀ s,(v s).eval x=coordinates T s) (hw : ∀ i y,(w i y).eval x=(ν i).real {y}) :
    (riskCircuit ε p v w).eval x = observableRisk T ν (readProbe x p) (ε.eval x) := by
  have ev (b : BinTable n m H Y) (g : ProbeCircuit V n m) := eval_chance x g ε (extend H b) T v 0 hv
  unfold riskCircuit observableRisk
  simp only [eval_sumArray,Circuit.eval,eval_prodArray,hw,binWeight,ev]

theorem eval_costCircuit (x : V→ℝ) (ε : Circuit V) (U : ℚ)
    (T : Public (Cell n m) Y n m N H) (v : Variables (Cell n m) Y n m N H → Circuit V)
    (w : Slots n m H → Option Y → Circuit V) (ν : Slots n m H → MeasureTheory.Measure (Option Y))
    (hv : ∀ s,(v s).eval x=coordinates T s) (hw : ∀ i y,(w i y).eval x=(ν i).real {y}) :
    (costCircuit ε U v w).eval x = observableCost T ν (ε.eval x) U := by
  have ev (b : BinTable n m H Y) (g : ProbeCircuit V n m) := eval_chance x g ε (extend H b) T v 0 hv
  unfold costCircuit observableCost charge
  simp only [eval_sumArray,Circuit.eval,eval_prodArray,hw,binWeight,ev,readProbe,
    eval_scalar,Rat.cast_natCast]
end GameUniqueness.EquilibriumCertificates.OrderedRing
