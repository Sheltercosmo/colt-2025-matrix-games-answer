import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The independent last-row test. The first factor of the product carries the
deleted data. A candidate can depend on this entire factor. Its per-fiber bound,
the covering of the bad event, and the size of the candidate list are inputs. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GameUniqueness

section IndependentTest

variable {D R Ω : Type*} [MeasurableSpace D] [MeasurableSpace R] [MeasurableSpace Ω]

theorem fresh_test_le (μ : Measure D) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hit : Set (D × R)} (hm : MeasurableSet hit) (p : ℝ≥0∞)
    (hf : ∀ d, ν (Prod.mk d ⁻¹' hit) ≤ p) :
    (μ.prod ν) hit ≤ p := by
  rw [Measure.prod_apply hm]
  calc
    _ ≤ ∫⁻ _ : D, p ∂μ := lintegral_mono hf
    _ = p := by simp

/-- In the atomless model it suffices to expose one scalar coordinate whose
coefficient, after fixing all the other data, is nonzero. -/
theorem fresh_affine_eq_null (μ : Measure D) (ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NoAtoms ν]
    (a b v : D → ℝ) (ha : ∀ d, a d ≠ 0)
    (hm : MeasurableSet {w : D × ℝ | a w.1 * w.2 + b w.1 = v w.1}) :
    (μ.prod ν) {w : D × ℝ | a w.1 * w.2 + b w.1 = v w.1} = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply fresh_test_le μ ν hm
  intro d
  calc
    _ ≤ ν {(v d - b d) / a d} := by
      apply measure_mono
      intro r hr
      change a d * r + b d = v d at hr
      change r = (v d - b d) / a d
      apply (eq_div_iff (ha d)).2
      linarith [mul_comm r (a d)]
    _ = 0 := measure_singleton _

/-- Union bound with an exceptional event, independent of measurability of
that exception. Each index can use its own independent-data decomposition. -/
theorem deletion_list_bound (P : Measure Ω) (μ : Measure D) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {N : ℕ} (chart : Fin N → Ω → D × R)
    (hmChart : ∀ i, Measurable (chart i))
    (hLaw : ∀ i, Measure.map (chart i) P = μ.prod ν)
    (hit : Fin N → Set (D × R)) (hm : ∀ i, MeasurableSet (hit i))
    (p : ℝ≥0∞) (hOne : ∀ i d, ν (Prod.mk d ⁻¹' hit i) ≤ p)
    (bad exc : Set Ω)
    (hCover : bad ⊆ exc ∪ ⋃ i, chart i ⁻¹' hit i) :
    P bad ≤ P exc + N * p := by
  classical
  have hSlot (i : Fin N) : P (chart i ⁻¹' hit i) ≤ p := by
    rw [← Measure.map_apply (hmChart i) (hm i), hLaw i]
    exact fresh_test_le μ ν (hm i) p (hOne i)
  calc
    P bad ≤ P (exc ∪ ⋃ i, chart i ⁻¹' hit i) := measure_mono hCover
    _ ≤ P exc + P (⋃ i, chart i ⁻¹' hit i) := measure_union_le _ _
    _ ≤ P exc + ∑' i, P (chart i ⁻¹' hit i) :=
      add_le_add_left (measure_iUnion_le _) _
    _ ≤ P exc + N * p := by
      rw [tsum_fintype]
      apply add_le_add_left
      calc
        _ ≤ ∑ _ : Fin N, p := Finset.sum_le_sum fun i _ => hSlot i
        _ = _ := by simp

end IndependentTest

/-- Reveal all coordinates other than a specified coordinate of an iid array.
With one draw interpreted as an entire row, this is the row-deletion chart. -/
theorem iid_delete_chart {R : Type*} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving
      (fun rows : Fin (n+1) → R => (fun j : Fin n => rows (i.succAbove j), rows i))
      (Measure.pi (fun _ : Fin (n+1) => ν))
      ((Measure.pi (fun _ : Fin n => ν)).prod ν) :=
  Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ => ν) i)

/-- Specialization to an actual matrix of iid rows. Slots can share the same
held-out row, so this directly handles all candidate bases for each row. -/
theorem iid_deletion_list_bound {R : Type*} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] {n N : ℕ}
    (index : Fin N → Fin (n+1))
    (hit : Fin N → Set ((Fin n → R) × R)) (hm : ∀ i, MeasurableSet (hit i))
    (p : ℝ≥0∞) (hOne : ∀ i d, ν (Prod.mk d ⁻¹' hit i) ≤ p)
    (bad exc : Set (Fin (n+1) → R))
    (hCover : bad ⊆ exc ∪ ⋃ i, (fun rows : Fin (n+1) → R =>
        (fun j : Fin n => rows ((index i).succAbove j), rows (index i))) ⁻¹' hit i) :
    (Measure.pi (fun _ : Fin (n+1) => ν)) bad ≤
      (Measure.pi (fun _ : Fin (n+1) => ν)) exc + N * p := by
  exact deletion_list_bound _ (Measure.pi (fun _ : Fin n => ν)) ν _
    (fun i => (iid_delete_chart ν (index i)).measurable)
    (fun i => (iid_delete_chart ν (index i)).map_eq) hit hm p hOne bad exc hCover

/-- Any fixed nontrivial real linear form in independent atomless payoffs
has zero probability of hitting any prescribed real target. No density is used. -/
theorem iid_row_dot_null (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    {n : ℕ} (w : Fin (n+1) → ℝ) (i : Fin (n+1)) (hi : w i ≠ 0) (v : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => ν))
      {r : Fin (n+1) → ℝ | ∑ j, w j * r j = v} = 0 := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let b := fun d : Fin n → ℝ => ∑ j, w (i.succAbove j) * d j
  let S : Set ((Fin n → ℝ) × ℝ) := {z | w i * z.2 + b z.1 = v}
  have hm : MeasurableSet S := by
    apply measurableSet_eq_fun _ measurable_const
    dsimp [b]
    fun_prop
  have h0 : (μ.prod ν) S = 0 :=
    fresh_affine_eq_null μ ν (fun _ => w i) b (fun _ => v) (fun _ => hi) hm
  let f := fun r : Fin (n+1) → ℝ => (fun j : Fin n => r (i.succAbove j), r i)
  have heq : {r : Fin (n+1) → ℝ | ∑ j, w j * r j = v} = f ⁻¹' S := by
    ext r
    change (∑ j, w j * r j) = v ↔ w i * r i + ∑ j, w (i.succAbove j) * r (i.succAbove j) = v
    rw [Fin.sum_univ_succAbove (fun j => w j * r j) i]
  rw [heq, ← Measure.map_apply (iid_delete_chart ν i).measurable hm,
    (iid_delete_chart ν i).map_eq]
  exact h0

/-- Absorb a linear prefactor, with an explicit degradation of the rate. -/
theorem linear_mul_exp_le (t b : ℝ) (hb : 0 < b) :
    t * Real.exp (-b * t) ≤ (2 / b) * Real.exp (-(b/2) * t) := by
  have h : (b/2) * t ≤ Real.exp ((b/2) * t) := by
    linarith [Real.add_one_le_exp ((b/2) * t)]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / b by positivity)
  have hcancel : (2 / b) * (b / 2 * t) = t := by
    field_simp [ne_of_gt hb]
    ring
  rw [hcancel] at h'
  calc
    _ ≤ (2 / b * Real.exp (b/2 * t)) * Real.exp (-b * t) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = (2 / b) * Real.exp (-(b/2) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Once the exceptional event is exponentially rare and list entropy is
strictly below the point-mass exponent, the final failure bound is exponential.
The hypothesis is the numerical estimate supplied by the deletion argument. -/
theorem exponential_conclusion (failure : ℕ → ℝ) (C₀ C₁ c₀ ρ rate : ℝ)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hc₀ : 0 < c₀) (hgap : ρ < rate)
    (hEstimate : ∀ n : ℕ, failure n ≤ C₀ * Real.exp (-c₀ * n)
        + (2*C₁) * (n * Real.exp (-(rate-ρ) * n))) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, failure n ≤ C * Real.exp (-c * n) := by
  let b := rate - ρ
  have hb : 0 < b := sub_pos.mpr hgap
  let c := min c₀ (b/2)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  have hC : 0 < C₀ + (2*C₁) * (2/b) := by positivity
  refine ⟨c, hc, _, hC, ?_⟩
  intro n
  have hc₁ : c ≤ c₀ := min_le_left _ _
  have hc₂ : c ≤ b/2 := min_le_right _ _
  have hmono (r : ℝ) (h : c ≤ r) :
      Real.exp (-r * n) ≤ Real.exp (-c * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg n))
  calc
    failure n ≤ C₀ * Real.exp (-c₀ * n) + (2*C₁) * (n * Real.exp (-b * n)) := hEstimate n
    _ ≤ C₀ * Real.exp (-c * n) + (2*C₁) * ((2/b) * Real.exp (-c * n)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hmono _ hc₁) hC₀.le
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (linear_mul_exp_le n b hb).trans
          (mul_le_mul_of_nonneg_left (hmono _ hc₂) (by positivity))
    _ = (C₀ + (2*C₁) * (2/b)) * Real.exp (-c * n) := by ring

/-- Apply to the output of `deletion_list_bound` at every dimension. The
three quantitative inputs are the exception probability, the number of slots
(including all rows and both players), and the per-slot small-ball probability. -/
theorem exponential_of_list_budget
    (failure exceptional hit : ℕ → ℝ≥0∞) (slots : ℕ → ℕ)
    (C₀ C₁ c₀ ρ rate : ℝ)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hc₀ : 0 < c₀) (hgap : ρ < rate)
    (hUnion : ∀ n, failure n ≤ exceptional n + slots n * hit n)
    (hException : ∀ n : ℕ, exceptional n ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * n)))
    (hSlots : ∀ n : ℕ, (slots n : ℝ) ≤ (2 * n) * Real.exp (ρ * n))
    (hHit : ∀ n : ℕ, hit n ≤ ENNReal.ofReal (C₁ * Real.exp (-rate * n))) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, (failure n).toReal ≤ C * Real.exp (-c * n) := by
  apply exponential_conclusion (fun n => (failure n).toReal) C₀ C₁ c₀ ρ rate hC₀ hC₁ hc₀ hgap
  intro n
  let e := C₀ * Real.exp (-c₀ * n)
  let p := C₁ * Real.exp (-rate * n)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hh : failure n ≤ ENNReal.ofReal (e + (slots n : ℝ) * p) := by
    rw [ENNReal.ofReal_add he (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact (hUnion n).trans (add_le_add (hException n) (mul_le_mul_left' (hHit n) _))
  calc
    (failure n).toReal ≤ e + (slots n : ℝ) * p :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hh
    _ ≤ e + (2 * n * Real.exp (ρ * n)) * p :=
      add_le_add_left (mul_le_mul_of_nonneg_right (hSlots n) hp) _
    _ = C₀ * Real.exp (-c₀ * n) + 2 * C₁ * (n * Real.exp (-(rate - ρ) * n)) := by
      dsimp [e, p]
      rw [show -(rate - ρ) * (n : ℝ) = ρ * n + -rate * n by ring, Real.exp_add]
      ring

end GameUniqueness
