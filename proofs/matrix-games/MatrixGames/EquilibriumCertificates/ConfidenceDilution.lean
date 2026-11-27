import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

/-!
# Confidence dilution by one private random choice

A solver with constant success and finite uniform expected query budget can be
run with an arbitrarily small positive probability. Otherwise it stops before
the first query. The added point represents that record. All observations
conditional on running the solver keep their original law.
-/

open MeasureTheory
open scoped ENNReal

namespace EquilibriumCertificates.ConfidenceDilution

variable {Ω X Θ : Type*} [MeasurableSpace Ω]

/-- The extra point is a stop before the first observation. -/
noncomputable def law (μ : Measure Ω) (r : ℝ) : Measure (Unit ⊕ Ω) :=
  ENNReal.ofReal (1-r) • Measure.dirac (.inl ()) +
    ENNReal.ofReal r • Measure.map Sum.inr μ

theorem law_isProbability (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : IsProbabilityMeasure (law μ r) := by
  constructor
  simp only [law, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.map_apply measurable_inr
    MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hr') hr]
  simp

def answer (fallback : X) (run : Ω → X) : Unit ⊕ Ω → X :=
  Sum.elim (fun _ => fallback) run

def queries (run : Ω → ℕ) : Unit ⊕ Ω → ℕ :=
  Sum.elim (fun _ => 0) run

/-- Probability of success contains all the successes on the run branch. -/
theorem success_lower [MeasurableSpace X] (μ : Measure Ω) (r : ℝ)
    (fallback : X) {run : Ω → X} (hm : Measurable run)
    {good : Set X} (hg : MeasurableSet good) :
    ENNReal.ofReal r * μ (run ⁻¹' good) ≤
      (law μ r) (answer fallback run ⁻¹' good) := by
  have h := (measurable_const : Measurable (fun _ : Unit => fallback)).sumElim hm
  have hs : MeasurableSet (answer fallback run ⁻¹' good) := h hg
  have he : Sum.inr ⁻¹' (answer fallback run ⁻¹' good) = run ⁻¹' good := rfl
  simp only [law, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inr hs, he]
  exact le_add_self

/-- Exact expected cost, with the extended expectation valid also at infinity. -/
theorem expected_queries (μ : Measure Ω) (r : ℝ) {run : Ω → ℕ} (hm : Measurable run) :
    (∫⁻ z, (queries run z : ℝ≥0∞) ∂law μ r) =
      ENNReal.ofReal r * ∫⁻ ω, (run ω : ℝ≥0∞) ∂μ := by
  have hm' : Measurable (fun z => (queries run z : ℝ≥0∞)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp
      ((measurable_const : Measurable (fun _ : Unit => (0 : ℕ))).sumElim hm)
  rw [law, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm', lintegral_map hm' measurable_inr]
  simp [queries]

/-- For any positive proposed cost floor, one thinning of a globally
correct bounded-budget algorithm gives positive success on *every* environment
and costs strictly less than the proposed floor on *every* environment.
The same probability, default answer and algorithm are used throughout. -/
theorem arbitrarily_cheap_global [MeasurableSpace X]
    (μ : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (μ θ)] (good : Θ → Set X)
    (hg : ∀ θ, MeasurableSet (good θ)) (fallback : X)
    {run : Ω → X} (hm : Measurable run) {τ : Ω → ℕ} (hτ : Measurable τ)
    {β B : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hB : 0 ≤ B)
    (hsuccess : ∀ θ, ENNReal.ofReal β ≤ μ θ (run ⁻¹' good θ))
    (hbudget : ∀ θ, (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ θ) ≤ ENNReal.ofReal B)
    {c : ℝ} (hc : 0 < c) :
    ∃ r α : ℝ, 0 < r ∧ r < 1 ∧ 0 < α ∧ α < 1 ∧
      ∀ θ, IsProbabilityMeasure (law (μ θ) r) ∧
        ENNReal.ofReal α ≤ (law (μ θ) r) (answer fallback run ⁻¹' good θ) ∧
        (∫⁻ z, (queries τ z : ℝ≥0∞) ∂law (μ θ) r) < ENNReal.ofReal c := by
  let r := min (1/2 : ℝ) (c / (2 * (B+1)))
  have hden : 0 < 2*(B+1) := by linarith
  have hr : 0 < r := lt_min (by norm_num) (div_pos hc hden)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have hprod : r * B < c := by
    have step : r * (2*(B+1)) ≤ c := (le_div_iff₀ hden).mp (min_le_right ..)
    nlinarith [mul_nonneg hr.le hB]
  refine ⟨r, r*β, hr, hr1, mul_pos hr hβ, ?_, ?_⟩
  · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hβ' hr.le) hr1
  · intro θ
    refine ⟨law_isProbability _ hr.le hr1.le, ?_, ?_⟩
    · rw [ENNReal.ofReal_mul hr.le]
      exact (mul_le_mul_left' (hsuccess θ) _).trans (success_lower _ _ _ hm (hg θ))
    · rw [expected_queries _ _ hτ]
      refine lt_of_le_of_lt (mul_le_mul_left' (hbudget θ) _) ?_
      rw [← ENNReal.ofReal_mul hr.le]
      exact (ENNReal.ofReal_lt_ofReal_iff hc).mpr hprod


/-- At a specified target success probability α, run a β-correct solver with
probability α/β and stop immediately otherwise. This bound is uniform over
all environments and uses the worst expected cost B of the supplied solver. -/
theorem prescribed_success [MeasurableSpace X]
    (μ : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (μ θ)] (good : Θ → Set X)
    (hg : ∀ θ, MeasurableSet (good θ)) (fallback : X)
    {run : Ω → X} (hm : Measurable run) {τ : Ω → ℕ} (hτ : Measurable τ)
    {α β B : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : 0 < β)
    (hsuccess : ∀ θ, ENNReal.ofReal β ≤ μ θ (run ⁻¹' good θ))
    (hbudget : ∀ θ, (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ θ) ≤ ENNReal.ofReal B) :
    ∀ θ, IsProbabilityMeasure (law (μ θ) (α / β)) ∧
      ENNReal.ofReal α ≤ (law (μ θ) (α/β)) (answer fallback run ⁻¹' good θ) ∧
      (∫⁻ z, (queries τ z : ℝ≥0∞) ∂law (μ θ) (α/β)) ≤ ENNReal.ofReal ((α/β)*B) := by
  have hr := div_nonneg hα hβ.le
  have hr1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
  intro θ
  refine ⟨law_isProbability _ hr hr1, ?_, ?_⟩
  · calc
      ENNReal.ofReal α = ENNReal.ofReal (α/β) * ENNReal.ofReal β := by
        rw [← ENNReal.ofReal_mul hr, div_mul_cancel₀ _ hβ.ne']
      _ ≤ _ := (mul_le_mul_left' (hsuccess θ) _).trans (success_lower _ _ _ hm (hg θ))
  · rw [expected_queries _ _ hτ, ENNReal.ofReal_mul hr]
    exact mul_le_mul_left' (hbudget θ) _

/-- Even the thinnings of one bounded globally correct solver contradict
a positive lower bound uniform in α. The quantifier over the hard environment
is inside the quantifiers over the solver's randomness and success level. -/
theorem no_uniform_positive_floor [MeasurableSpace X]
    (μ : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (μ θ)] (good : Θ → Set X)
    (hg : ∀ θ, MeasurableSet (good θ)) (fallback : X)
    {run : Ω → X} (hm : Measurable run) {τ : Ω → ℕ} (hτ : Measurable τ)
    {β B : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hB : 0 ≤ B)
    (hsuccess : ∀ θ, ENNReal.ofReal β ≤ μ θ (run ⁻¹' good θ))
    (hbudget : ∀ θ, (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ θ) ≤ ENNReal.ofReal B) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ r α : ℝ, 0 < r → r < 1 → 0 < α → α < 1 →
      (∀ θ, ENNReal.ofReal α ≤ (law (μ θ) r) (answer fallback run ⁻¹' good θ)) →
      ∃ θ, ENNReal.ofReal c ≤ ∫⁻ z, (queries τ z : ℝ≥0∞) ∂law (μ θ) r := by
  rintro ⟨c,hc,lower⟩
  obtain ⟨r,α,hr,hr1,ha,ha1,witness⟩ :=
    arbitrarily_cheap_global μ good hg fallback hm hτ hβ hβ' hB hsuccess hbudget hc
  obtain ⟨θ,hard⟩ := lower r α hr hr1 ha ha1 (fun θ => (witness θ).2.1)
  exact (not_le_of_gt (witness θ).2.2) hard

end EquilibriumCertificates.ConfidenceDilution
