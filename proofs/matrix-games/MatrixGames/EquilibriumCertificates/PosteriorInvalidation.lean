import MatrixGames.EquilibriumCertificates.SupportEnvelope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The posterior invalidation step, for a single returned recommendation.
A product posterior may give many rows modest chances of exceeding their margins.
Only the shift of the recommendation's shared baseline needs separate control. -/

namespace GameUniqueness.EquilibriumCertificates
open MeasureTheory Real Set
open scoped BigOperators

variable {R C : Type*} [Fintype R] [Fintype C]

def shiftRows (A : R → C → ℝ) (θ : R → ℝ) : R → C → ℝ :=
  fun i j => A i j + θ i

omit [Fintype R] in
theorem shifted_row (A : R → C → ℝ) {q : C → ℝ} (hq : IsStrategy q) (θ : R → ℝ) (i : R) :
    rowPay (shiftRows A θ) q i = rowPay A q i + θ i := by
  simp [rowPay, shiftRows, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,hq.2]

theorem shifted_baseline (A : R → C → ℝ) (p : R → ℝ) {q : C → ℝ}
    (hq : IsStrategy q) (θ : R → ℝ) :
    baseline (shiftRows A θ) p q = baseline A p q + ∑ i, p i * θ i := by
  simp [baseline, shifted_row A hq, mul_add, Finset.sum_add_distrib]

theorem shifted_invalid {A : R → C → ℝ} {p : R → ℝ} {q : C → ℝ} (hq : IsStrategy q)
    {θ : R → ℝ} {r ε : ℝ} (hbase : ∑ i, p i * θ i ≤ r) {i : R}
    (h : rowSlack A ε p q i + r < θ i) : ¬ Good (shiftRows A θ) ε p q := by
  rintro ⟨_,_,hr,_⟩
  have hb := hr i
  rw [shifted_row A hq,shifted_baseline A p hq] at hb
  unfold rowSlack at h
  linarith

theorem independent_hit (ν : R → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (I : R → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (b : R → ℝ)
    (lower : ∀ i, b i ≤ (ν i).real (I i)) :
    1 - exp (-(∑ i, b i)) ≤ (Measure.pi ν).real {θ | ∃ i, θ i ∈ I i} := by
  classical
  let H := {θ : R → ℝ | ∃ i, θ i ∈ I i}
  have hm : MeasurableSet H := by
    change MeasurableSet {θ : R → ℝ | ∃ i, θ i ∈ I i}
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (hI i)
  have hco : Hᶜ = Set.pi Set.univ (fun i => (I i)ᶜ) := by
    ext θ
    simp [H,Set.mem_pi]
  have prob := measureReal_compl (μ := Measure.pi ν) hm
  rw [measureReal_univ_eq_one,hco,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod] at prob
  have bound : (∏ i, ((ν i) ((I i)ᶜ)).toReal) ≤ ∏ i, exp (-b i) := by
    apply Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
    intro i _
    change (ν i).real ((I i)ᶜ) ≤ _
    rw [measureReal_compl (hI i), measureReal_univ_eq_one]
    linarith [Real.add_one_le_exp (-b i),lower i]
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at bound
  change _ ≤ (Measure.pi ν).real H
  linarith

/-- Quantifies the cost of a return under a product posterior. Every hit identifies
a deviation of this very pair, even if the pair was selected from the data. -/
theorem product_shift_invalidation (A : R → C → ℝ) (ε r : ℝ) (p : R → ℝ)
    {q : C → ℝ} (hq : IsStrategy q) (ν : R → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (I : R → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (b : R → ℝ)
    (lower : ∀ i, b i ≤ (ν i).real (I i))
    (cross : ∀ i u, u ∈ I i → rowSlack A ε p q i + r < u) :
    1 - exp (-(∑ i, b i)) ≤ (Measure.pi ν).real {θ | ¬Good (shiftRows A θ) ε p q} +
       (Measure.pi ν).real {θ | r < ∑ i, p i * θ i} := by
  refine (independent_hit ν I hI b lower).trans ?_
  refine (measureReal_mono (μ := Measure.pi ν) ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le {θ | ¬ Good (shiftRows A θ) ε p q} {θ | r < ∑ i, p i * θ i})
  rintro θ ⟨i,hi⟩
  by_cases bad : r < ∑ j, p j * θ j
  · exact Or.inr bad
  · exact Or.inl (shifted_invalid hq (le_of_not_gt bad) (cross i (θ i) hi))

end GameUniqueness.EquilibriumCertificates
