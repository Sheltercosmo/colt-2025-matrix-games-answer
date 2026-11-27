import MatrixGames.EquilibriumCertificates.PhysicalFeasibilityCircuit
import MatrixGames.EquilibriumCertificates.LocalAdaptationProfile

/-! # Rational circuits for a variable observation center, policy and board -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel ObservationBins NoiseNet NoiseTables
open MeasureTheory Finset Set ReportLottery
open scoped ENNReal BigOperators
variable {n m H N : ℕ} {η ξ h r : ℚ} {V : Type}

def movingOverlap (lo hi : Circuit V) (r : ℚ) (z : Circuit V) : Circuit V :=
  .mul (cmax (difference (cmin hi (.add z (scalar r))) (cmax lo (difference z (scalar r)))) (scalar 0))
    (scalar ((2*r)⁻¹))

theorem movingOverlap_eval (x : V→ℝ) (lo hi : Circuit V) (r : ℚ) (z : Circuit V) :
    (movingOverlap lo hi r z).eval x=fraction (lo.eval x) (hi.eval x) (z.eval x) r := by
  simp [movingOverlap,eval_cmax,eval_cmin,difference,Circuit.eval,fraction,div_eq_mul_inv,sub_eq_add_neg]

def movingEdge (o : Circuit V) (h : ℚ) (j : ℤ) := Circuit.add o (scalar (h*(j:ℚ)))

def movingSymbol (d : NetMember η ξ) (o z : Circuit V) (h r : ℚ) (j : ℤ) :=
  sumArray fun i => Circuit.mul (scalar (mass d.1 i))
    (movingOverlap (movingEdge o h j) (movingEdge o h (j+1)) r (.add z (scalar (output d.1 η i))))

theorem movingSymbol_eval (x : V→ℝ) (d : NetMember η ξ) (o z : Circuit V) (h r : ℚ) (j : ℤ) :
    (movingSymbol d o z h r j).eval x=netFraction d (z.eval x) (o.eval x) h r j := by
  simp [movingSymbol,eval_sumArray,Circuit.eval,Term.eval,movingOverlap_eval,movingEdge,netFraction,edge]

def freeWeights (W : Finset ℤ) (d : Cell n m→NetMember η ξ) (o : Cell n m→Circuit V)
    (z : Fin n→Fin m→Circuit V) (h r : ℚ) (i : Slots n m H) : Option W→Circuit V
  | some j => movingSymbol (d i.2) (o i.2) (z i.2.1 i.2.2) h r j.val
  | none => difference (scalar 1) (sumArray fun j : W => movingSymbol (d i.2) (o i.2) (z i.2.1 i.2.2) h r j.val)

set_option maxHeartbeats 800000 in
theorem freeWeights_eval (x : V→ℝ) (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (d : Cell n m→NetMember η ξ)
    (o : Cell n m→Circuit V) (z : Fin n→Fin m→Circuit V) (hp : 0<h) (rp : 0<r) (i : Slots n m H) (y : Option W) :
    (freeWeights W d o z h r i y).eval x=
      (channel (gridEncoder W (fun a => (o a).eval x) (h:ℝ) (r:ℝ) (Rat.cast_pos.mpr rp))
        (netOracle (fun a b => (z a b).eval x) ep xp d) i).real {y} := by
  cases y with
  | some j =>
    exact (movingSymbol_eval x (d i.2) (o i.2) (z i.2.1 i.2.2) h r j.val).trans
      (retained_probability (A:=fun a b => (z a b).eval x) ep xp d W (fun a => (o a).eval x)
        (Rat.cast_pos.mpr hp) (Rat.cast_pos.mpr rp) i.2 j).symm
  | none =>
    unfold channel
    rw [overflow_probability (A:=fun a b => (z a b).eval x) ep xp d W (fun a => (o a).eval x)
      (Rat.cast_pos.mpr hp) (Rat.cast_pos.mpr rp) i.2]
    simp [freeWeights,difference,Circuit.eval,eval_sumArray,movingSymbol_eval,sub_eq_add_neg]

def freeRisk (W : Finset ℤ) (P : Parameters n m W N H→Circuit V) (o : Cell n m→Circuit V)
    (z : Fin n→Fin m→Circuit V) (h r ε α : ℚ) (η ξ : ℚ) :=
  allOf ((enumeration (Cell n m→NetMember η ξ)).map fun d =>
    compare (riskCircuit (scalar ε) (.failure z) P (freeWeights W d o z h r)) (scalar α))

theorem freeRisk_iff (x : V→ℝ) (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (T : Public (Cell n m) W n m N H)
    (P : Parameters n m W N H→Circuit V) (o : Cell n m→Circuit V) (z : Fin n→Fin m→Circuit V)
    (hp : 0<h) (rp : 0<r) (ε α : ℚ) (pol : ∀ v,(P v).eval x=coordinates T v) :
    (freeRisk W P o z h r ε α η ξ).holds x ↔
      ∀ d : Cell n m→NetMember η ξ, observableRisk T
        (channel (gridEncoder W (fun a => (o a).eval x) (h:ℝ) (r:ℝ) (Rat.cast_pos.mpr rp))
         (netOracle (fun i j => (z i j).eval x) ep xp d)) (.failure (fun i j => (z i j).eval x)) ε≤α := by
  simp only [freeRisk,allOf_holds,List.forall_mem_map,mem_enumeration,true_implies,compare_holds,eval_scalar]
  apply forall_congr';intro d
  rw [eval_riskCircuit x _ _ T _ _ _ pol (freeWeights_eval x ep xp W d o z hp rp)]
  rfl

def freeCost (W : Finset ℤ) (P : Parameters n m W N H→Circuit V)
    (d : Cell n m→NetMember η ξ) (o : Cell n m→Circuit V) (z : Fin n→Fin m→Circuit V)
    (h r ε : ℚ) (U : ℕ) := costCircuit (scalar ε) U P (freeWeights W d o z h r)

theorem freeCost_eval (x : V→ℝ) (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (T : Public (Cell n m) W n m N H)
    (P : Parameters n m W N H→Circuit V) (d : Cell n m→NetMember η ξ) (o : Cell n m→Circuit V)
    (z : Fin n→Fin m→Circuit V) (hp : 0<h) (rp : 0<r) (ε : ℚ) (U : ℕ) (pol : ∀ v,(P v).eval x=coordinates T v) :
    (freeCost W P d o z h r ε U).eval x=observableCost T
      (channel (gridEncoder W (fun a => (o a).eval x) (h:ℝ) (r:ℝ) (Rat.cast_pos.mpr rp))
        (netOracle (fun i j => (z i j).eval x) ep xp d)) ε U := by
  exact eval_costCircuit x _ U T _ _ _ pol (freeWeights_eval x ep xp W d o z hp rp)

end GameUniqueness.EquilibriumCertificates.OrderedRing
