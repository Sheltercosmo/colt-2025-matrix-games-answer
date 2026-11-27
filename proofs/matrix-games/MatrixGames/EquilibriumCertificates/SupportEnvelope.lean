import MatrixGames.MeasurableSaddleSelectors
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real

/-! Payoff margins, the support footprint, and regrouping the certificate infimum.
The empty infimum has value infinity, including at an infeasible support budget. -/

namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators ENNReal
variable {R C : Type*} [Fintype R] [Fintype C]

noncomputable def baseline (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) : ℝ :=
  ∑ i, p i * rowPay A q i

def Good (A : R → C → ℝ) (ε : ℝ) (p : R → ℝ) (q : C → ℝ) : Prop :=
  IsStrategy p ∧ IsStrategy q ∧
  (∀ i, rowPay A q i - baseline A p q ≤ ε) ∧
  (∀ j, baseline A p q - colPay A p j ≤ ε)

noncomputable def rowSlack (A : R → C → ℝ) (ε : ℝ) (p : R → ℝ) (q : C → ℝ) (i : R) :=
  ε + baseline A p q - rowPay A q i

noncomputable def colSlack (A : R → C → ℝ) (ε : ℝ) (p : R → ℝ) (q : C → ℝ) (j : C) :=
  ε - baseline A p q + colPay A p j

structure StrictAnswer (A : R → C → ℝ) (ε : ℝ) where
  p : R → ℝ
  q : C → ℝ
  rowStrategy : IsStrategy p
  colStrategy : IsStrategy q
  rowStrict : ∀ i, p i < 1 → 0 < rowSlack A ε p q i
  colStrict : ∀ j, q j < 1 → 0 < colSlack A ε p q j

theorem saddle_baseline {A : R → C → ℝ} {p : R → ℝ} {q : C → ℝ} {v : ℝ}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) : baseline A p q = v := by
  apply le_antisymm
  · calc
      baseline A p q ≤ ∑ i, p i * v :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq.2 i) (hp.1.1 i)
      _ = v := by rw [← Finset.sum_mul, hp.1.2, one_mul]
  · rw [baseline, expectedPay_comm]
    calc
      v = ∑ j, v * q j := by rw [← Finset.mul_sum, hq.1.2, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hp.2 j) (hq.1.1 j)

noncomputable def selectedStrict [Nonempty R] [Nonempty C] (A : R → C → ℝ)
    {ε : ℝ} (hε : 0 < ε) : StrictAnswer A ε := by
  let hp := (Selector.optimal A).1
  let hq := (Selector.optimal A).2
  refine ⟨Selector.p A, Selector.q A, hp.1, hq.1, ?_, ?_⟩
  · intro i _
    rw [rowSlack, saddle_baseline hp hq]
    linarith [hq.2 i]
  · intro j _
    rw [colSlack, saddle_baseline hp hq]
    linarith [hp.2 j]

noncomputable def precision {A : R → C → ℝ} {ε : ℝ} (η : ℝ) (x : StrictAnswer A ε) : ℝ≥0∞ :=
  ENNReal.ofReal (η ^ 2 * (
    (∑ i : R, if x.p i < 1 then (1 - x.p i)^2 / (rowSlack A ε x.p x.q i)^2 else 0) +
    (∑ j : C, if x.q j < 1 then (1 - x.q j)^2 / (colSlack A ε x.p x.q j)^2 else 0)))

/-- Count by taking all cells in the selected rows and then the remaining rows
in the selected columns. -/
def cellCount (n m a b : ℕ) := m * a + (n - a) * b

theorem cellCount_formula {n m a b : ℕ} (ha : a ≤ n) :
    cellCount n m a b = m * a + n * b - a * b := by
  unfold cellCount
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right b ha
  omega

theorem cellCount_mono {n m a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂)
    (hb : b₁ ≤ b₂) (han : a₂ ≤ n) (hbm : b₂ ≤ m) :
    cellCount n m a₁ b₁ ≤ cellCount n m a₂ b₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hs : n - a₁ = d + (n - (a₁ + d)) := by omega
  unfold cellCount
  rw [hs, Nat.add_mul, Nat.mul_add]
  have h := Nat.mul_le_mul_left d (hb.trans hbm)
  have h' := Nat.mul_le_mul_left (n - (a₁ + d)) hb
  rw [Nat.mul_comm d m] at h
  omega

variable {A : R → C → ℝ} {ε : ℝ}

noncomputable def footprint (x : StrictAnswer A ε) : ℕ :=
  cellCount (Fintype.card R) (Fintype.card C) (support x.p).card (support x.q).card

abbrev Budget (R C : Type*) [Fintype R] [Fintype C] :=
  Fin (Fintype.card R + 1) × Fin (Fintype.card C + 1)

def fits (x : StrictAnswer A ε) (b : Budget R C) : Prop :=
  (support x.p).card ≤ b.1.val ∧ (support x.q).card ≤ b.2.val

noncomputable def ownBudget (x : StrictAnswer A ε) : Budget R C :=
  (⟨(support x.p).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩,
   ⟨(support x.q).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)

noncomputable def budgetSlope (A : R → C → ℝ) (ε η : ℝ) (b : Budget R C) : ℝ≥0∞ :=
  ⨅ x : {x : StrictAnswer A ε // fits x b}, precision η x.val

theorem support_envelope (A : R → C → ℝ) (ε η : ℝ) {L : ℝ≥0∞}
    (hL : L ≠ 0) (hLf : L ≠ ⊤) :
    (⨅ x : StrictAnswer A ε, (footprint x : ℝ≥0∞) + L * precision η x) =
    ⨅ b : Budget R C,
      (cellCount (Fintype.card R) (Fintype.card C) b.1.val b.2.val : ℝ≥0∞) +
      L * budgetSlope A ε η b := by
  apply le_antisymm
  · apply le_iInf
    intro b
    rw [budgetSlope, ENNReal.mul_iInf_of_ne hL hLf, ENNReal.add_iInf]
    apply le_iInf
    rintro ⟨x, hx⟩
    refine (iInf_le _ x).trans (add_le_add_right ?_ _)
    exact_mod_cast cellCount_mono hx.1 hx.2 (Nat.le_of_lt_succ b.1.isLt)
      (Nat.le_of_lt_succ b.2.isLt)
  · apply le_iInf
    intro x
    refine (iInf_le _ (ownBudget x)).trans (add_le_add_left (mul_le_mul_left' ?_ _) _)
    exact iInf_le (fun y : {y : StrictAnswer A ε // fits y (ownBudget x)} =>
      precision η y.val) ⟨x, le_rfl, le_rfl⟩

end GameUniqueness.EquilibriumCertificates
