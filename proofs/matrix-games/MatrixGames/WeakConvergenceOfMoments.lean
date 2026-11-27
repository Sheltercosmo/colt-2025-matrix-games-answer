import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Fixed positive orders, with explicitly eventual moment hypotheses. The
values at the finitely many small dimensions are unrestricted. -/
open Filter MeasureTheory
open scoped Topology
namespace GameUniqueness.Moments

private theorem clip_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (hsq : Integrable (fun x => (f x)^2) μ) {K : ℝ} (hK : 0 < K) :
    0 ≤ (∫ x, f x ∂μ) - ∫ x, min (f x) K ∂μ ∧
    (∫ x, f x ∂μ) - (∫ x, min (f x) K ∂μ) ≤ (∫ x, (f x)^2 ∂μ) / K := by
  have hfi : Integrable f μ :=
    ((integrable_const (1 : ℝ)).add hsq).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos x)]
        change f x ≤ 1 + (f x)^2
        nlinarith [sq_nonneg (f x - 1)])
  have hci : Integrable (fun x => min (f x) K) μ :=
    (integrable_const K).mono' (hf.min continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hpos x) hK.le)]
        exact min_le_right _ _)
  constructor
  · exact sub_nonneg.mpr (integral_mono hci hfi (fun x => min_le_left _ _))
  · rw [← integral_sub hfi hci, ← integral_div]
    apply integral_mono (hfi.sub hci) (hsq.div_const K)
    intro x
    change f x - min (f x) K ≤ (f x)^2 / K
    by_cases hx : f x ≤ K
    · simpa [min_eq_left hx] using div_nonneg (sq_nonneg (f x)) hK.le
    · rw [min_eq_right (le_of_not_ge hx), le_div_iff₀ hK]
      nlinarith [mul_nonneg (hpos x) (sub_nonneg.mpr (le_of_not_ge hx)), sq_nonneg K]

theorem integral_tendsto_of_weak_and_square_bound
    (laws : ℕ → ProbabilityMeasure ℝ) (limit : ProbabilityMeasure ℝ)
    (weak : Tendsto laws atTop (𝓝 limit))
    (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (M : ℝ) (limitInt : Integrable (fun x => (f x)^2) (limit : Measure ℝ))
    (hM : ∀ᶠ n in atTop, Integrable (fun x => (f x)^2) (laws n : Measure ℝ) ∧
      (∫ x, (f x)^2 ∂(laws n : Measure ℝ)) ≤ M) :
    Tendsto (fun n => ∫ x, f x ∂(laws n : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(limit : Measure ℝ))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let B := max 1 (max M (∫ x, (f x)^2 ∂(limit : Measure ℝ)))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K := 4 * B / ε
  have hK : 0 < K := div_pos (mul_pos (by norm_num) hB) hε
  have budget : B / K ≤ ε / 4 := by
    apply (div_le_iff₀ hK).mpr
    dsimp [K]
    apply le_of_eq
    field_simp [ne_of_gt hε]; ring
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min (f x) K) (hf.min continuous_const) K (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hpos x) hK.le)]
      exact min_le_right _ _)
  have hg := (Metric.tendsto_nhds.mp
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak g)) (ε/2) (half_pos hε)
  filter_upwards [hg, hM] with n hn hm
  have h1 := clip_error (laws n : Measure ℝ) f hf hpos hm.1 hK
  have h2 := clip_error (limit : Measure ℝ) f hf hpos limitInt hK
  have b1 : (∫ x, (f x)^2 ∂(laws n : Measure ℝ)) / K ≤ ε / 4 :=
    (div_le_div_of_nonneg_right (hm.2.trans ((le_max_left _ _).trans (le_max_right _ _))) hK.le).trans budget
  have b2 : (∫ x, (f x)^2 ∂(limit : Measure ℝ)) / K ≤ ε / 4 :=
    (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hK.le).trans budget
  change dist (∫ x, min (f x) K ∂(laws n : Measure ℝ))
    (∫ x, min (f x) K ∂(limit : Measure ℝ)) < ε / 2 at hn
  rw [Real.dist_eq, abs_lt] at hn ⊢
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hn.1,hn.2]

theorem fixed_abs_moment (s : ℝ) (hs : 0 < s)
    (laws : ℕ → ProbabilityMeasure ℝ) (limit : ProbabilityMeasure ℝ)
    (weak : Tendsto laws atTop (𝓝 limit)) (M : ℝ)
    (limitInt : Integrable (fun x : ℝ => (|x| ^ s)^2) (limit : Measure ℝ))
    (hM : ∀ᶠ n in atTop, Integrable (fun x : ℝ => (|x| ^ s)^2) (laws n : Measure ℝ) ∧
      (∫ x : ℝ, (|x| ^ s)^2 ∂(laws n : Measure ℝ)) ≤ M) :
    Tendsto (fun n => ∫ x : ℝ, |x| ^ s ∂(laws n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, |x| ^ s ∂(limit : Measure ℝ))) :=
  integral_tendsto_of_weak_and_square_bound laws limit weak _ 
    ((Real.continuous_rpow_const hs.le).comp continuous_abs)
    (fun x => Real.rpow_nonneg (abs_nonneg x) _) M limitInt hM

end GameUniqueness.Moments
