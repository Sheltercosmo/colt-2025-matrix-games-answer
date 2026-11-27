import MatrixGames.EquilibriumCertificates.OrderedRingCircuits
import MatrixGames.EquilibriumCertificates.EmpiricalReportRisk

/-! Ordered-ring expressions for both equilibrium regrets, including inadmissible reports. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open ReportLottery Finset
open scoped BigOperators
variable {V I : Type*} {n m : ℕ}

def eqBit (f g : Circuit V) := Circuit.mul (leBit f g) (leBit g f)
def chooseBit (p f g : Circuit V) := Circuit.add (.mul p f) (.mul (difference (scalar 1) p) g)
def cmin (f g : Circuit V) := chooseBit (leBit f g) f g
def cmax (f g : Circuit V) := chooseBit (leBit f g) g f

@[simp] theorem eval_scalar (x : V→ℝ) (a : ℚ) : (scalar a).eval x=(a:ℝ) := rfl
@[simp] theorem eval_var (x : V→ℝ) (v : V) : (variableAt v).eval x=x v := rfl
@[simp] theorem eval_eqBit (x : V→ℝ) (f g : Circuit V) :
    (eqBit f g).eval x = if f.eval x = g.eval x then 1 else 0 := by
  rcases lt_trichotomy (f.eval x) (g.eval x) with h|h|h
  · simp [eqBit,Circuit.eval,h.le,not_le_of_gt h,h.ne]
  · simp [eqBit,Circuit.eval,h]
  · simp [eqBit,Circuit.eval,h.le,not_le_of_gt h,h.ne']
@[simp] theorem eval_cmin (x : V→ℝ) (f g : Circuit V) : (cmin f g).eval x = min (f.eval x) (g.eval x) := by
  by_cases h : f.eval x ≤ g.eval x <;> simp [cmin,chooseBit,difference,Circuit.eval,eval_leBit,h,min_def]
@[simp] theorem eval_cmax (x : V→ℝ) (f g : Circuit V) : (cmax f g).eval x = max (f.eval x) (g.eval x) := by
  by_cases h : f.eval x ≤ g.eval x <;> simp [cmax,chooseBit,difference,Circuit.eval,eval_leBit,h,max_def]

open Classical in
theorem prod_bits [Fintype I] (P : I→Prop) :
    (∏ i, (if P i then (1:ℝ) else 0)) = if ∀i,P i then 1 else 0 := by
  classical
  by_cases h : ∀ i,P i
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

def strategyBit [Fintype I] [Encodable I] (p : I→Circuit V) := Circuit.mul
  (prodArray fun i => leBit (scalar 0) (p i)) (eqBit (sumArray p) (scalar 1))

open Classical in
theorem eval_strategyBit [Fintype I] [Encodable I] (x : V→ℝ) (p : I→Circuit V) :
    (strategyBit p).eval x = if IsStrategy (fun i => (p i).eval x) then 1 else 0 := by
  simp only [strategyBit,Circuit.eval,eval_prodArray,eval_leBit,eval_scalar,Rat.cast_zero,eval_eqBit,
    eval_sumArray,Rat.cast_one,prod_bits,IsStrategy]
  split_ifs <;> simp_all

def rowCircuit (A : Fin n→Fin m→Circuit V) (q : Fin m→Circuit V) (i : Fin n) :=
  sumArray fun j => Circuit.mul (A i j) (q j)
def colCircuit (A : Fin n→Fin m→Circuit V) (p : Fin n→Circuit V) (j : Fin m) :=
  sumArray fun i => Circuit.mul (p i) (A i j)
def baselineCircuit (A : Fin n→Fin m→Circuit V) (p : Fin n→Circuit V) (q : Fin m→Circuit V) :=
  sumArray fun i => Circuit.mul (p i) (rowCircuit A q i)

def goodBit (A : Fin n→Fin m→Circuit V) (e : Circuit V) (p : Fin n→Circuit V) (q : Fin m→Circuit V) :=
  let b := baselineCircuit A p q
  Circuit.mul (.mul (strategyBit p) (strategyBit q)) (.mul
    (prodArray fun i => leBit (difference (rowCircuit A q i) b) e)
    (prodArray fun j => leBit (difference b (colCircuit A p j)) e))

def errorBit (A : Fin n→Fin m→Circuit V) (e : Circuit V) (p : Fin n→Circuit V) (q : Fin m→Circuit V) :=
  difference (scalar 1) (goodBit A e p q)

open Classical in
theorem eval_goodBit (x : V→ℝ) (A : Fin n→Fin m→Circuit V) (e : Circuit V)
    (p : Fin n→Circuit V) (q : Fin m→Circuit V) : (goodBit A e p q).eval x =
    if Good (fun i j => (A i j).eval x) (e.eval x) (fun i => (p i).eval x) (fun j => (q j).eval x) then 1 else 0 := by
  simp only [goodBit,Circuit.eval,eval_strategyBit,eval_prodArray,eval_leBit,difference,rowCircuit,colCircuit,baselineCircuit,
    eval_sumArray,Circuit.eval,prod_bits,Good,baseline,rowPay,colPay,sub_eq_add_neg]
  split_ifs <;> simp_all

theorem eval_errorBit (x : V→ℝ) (A : Fin n→Fin m→Circuit V) (e : Circuit V)
    (p : Fin n→Circuit V) (q : Fin m→Circuit V) : (errorBit A e p q).eval x =
      bit (fun i j => (A i j).eval x) (e.eval x) (fun i => (p i).eval x,fun j => (q j).eval x) := by
  classical
  simp only [errorBit,difference,Circuit.eval,eval_scalar,Rat.cast_one,eval_goodBit,bit,errors,Set.mem_setOf_eq]
  split_ifs <;> simp_all

end GameUniqueness.EquilibriumCertificates.OrderedRing
