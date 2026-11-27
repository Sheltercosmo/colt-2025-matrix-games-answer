import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Poissonizing the marked support formula. A support of size k contributes
the factor choose(k+u,k) F^u when there are u unused row actions. The same
factor arises on the column side. The support formula for the underlying game
is an input; the normalization and product law below are proved. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace GameUniqueness.Poissonization

noncomputable def extensionWeight (k u : ℕ) (F : ℝ≥0) : ℝ :=
  ((k+u).choose k : ℝ) * (F : ℝ)^u

/-- The fixed-mark one-deletion likelihood identity in division-free form.
It remains well-defined even when the passing probability is zero. -/
theorem one_deletion (k u : ℕ) (F : ℝ≥0) :
    ((u:ℝ)+1) * extensionWeight k (u+1) F =
      ((k:ℝ)+u+1) * (F:ℝ) * extensionWeight k u F := by
  have h := Nat.choose_mul_succ_eq (k+u) k
  rw [show k+u+1-k = u+1 by omega] at h
  have hr : ((k+u).choose k : ℝ) * (k+u+1) =
       ((k+(u+1)).choose k : ℝ) * (u+1) := by exact_mod_cast h
  unfold extensionWeight
  rw [pow_succ]
  linear_combination -(F:ℝ)^u*F * hr

noncomputable def markedWeight (r F : ℝ≥0) (k : ℕ) : ℝ :=
  (r : ℝ)^k / (k.factorial : ℝ) * Real.exp ((r:ℝ) * F - r)

theorem markedWeight_nonneg (r F : ℝ≥0) (k : ℕ) : 0 ≤ markedWeight r F k := by
  unfold markedWeight
  positivity

/-- Exact cancellation of the factorials from dimension sampling and label
counting, including zero passing probabilities and zero unused actions. -/
theorem poissonize_one (r F : ℝ≥0) (k u : ℕ) :
    poissonPMFReal r (k+u) * extensionWeight k u F =
      markedWeight r F k * poissonPMFReal (r*F) u := by
  simp only [poissonPMFReal, extensionWeight, markedWeight, NNReal.coe_mul, Nat.cast_add_choose,
    pow_add, mul_pow]
  have hexp : Real.exp (- (r:ℝ)) =
      Real.exp ((r:ℝ)*F-r) * Real.exp (-((r:ℝ)*F)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp
  ring

/-- In dimensions (k+u,k+v), including the dimension sampling factors. -/
noncomputable def cellWeight (r s F G : ℝ≥0) (k u v : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((poissonPMFReal r (k+u) * extensionWeight k u F) *
    (poissonPMFReal s (k+v) * extensionWeight k v G))

noncomputable def markMass (r s F G : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (markedWeight r F k) * ENNReal.ofReal (markedWeight s G k)

theorem cellWeight_factor (r s F G : ℝ≥0) (k u v : ℕ) :
    cellWeight r s F G k u v =
      markMass r s F G k * poissonPMF (r*F) u * poissonPMF (s*G) v := by
  unfold cellWeight markMass
  rw [poissonize_one, poissonize_one]
  simp only [ENNReal.ofReal_mul (mul_nonneg (markedWeight_nonneg ..) poissonPMFReal_nonneg),
    ENNReal.ofReal_mul (markedWeight_nonneg ..)]
  have h (t : ℝ≥0) (a : ℕ) : poissonPMF t a = ENNReal.ofReal (poissonPMFReal t a) := rfl
  rw [h, h]
  ac_rfl

/-- Summing unused actions changes only the law of the mark. -/
theorem cellWeight_marginal (r s F G : ℝ≥0) (k : ℕ) :
    ∑' u, ∑' v, cellWeight r s F G k u v = markMass r s F G k := by
  simp_rw [cellWeight_factor, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- As an equality of measures, the normalized residual counts have the
product of the two ordinary Poisson laws. -/
theorem cellWeight_conditional (r s F G : ℝ≥0) (k u v : ℕ)
    (hr : 0 < r) (hs : 0 < s) :
    cellWeight r s F G k u v / markMass r s F G k =
      ((poissonMeasure (r*F)).prod (poissonMeasure (s*G))) {(u,v)} := by
  have hpos (t f : ℝ≥0) (ht : 0 < t) : 0 < markedWeight t f k := by
    unfold markedWeight
    positivity
  have hw : markMass r s F G k ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (hpos r F hr)).ne'
      (ENNReal.ofReal_pos.mpr (hpos s G hs)).ne'
  have hfin : markMass r s F G k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [cellWeight_factor, mul_assoc, mul_comm, mul_div_assoc, ENNReal.div_self hw hfin, mul_one]
  rw [← singleton_prod_singleton, Measure.prod_prod]
  simp only [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Integrated factorization for arbitrary mark spaces, including continuous
marks. Rectangles of this form specify the joint marked conditional distribution. -/
theorem marked_factorization {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (E : Set Θ)
    (r s : ℝ≥0) (F G : Θ → ℝ≥0) (k u v : ℕ) :
    (∫⁻ θ in E, cellWeight r s (F θ) (G θ) k u v ∂μ) =
      ∫⁻ θ in E, markMass r s (F θ) (G θ) k *
        poissonPMF (r * F θ) u * poissonPMF (s * G θ) v ∂μ := by
  simp_rw [cellWeight_factor]

theorem measurable_cellWeight {Θ : Type*} [MeasurableSpace Θ] (r s : ℝ≥0)
    {F G : Θ → ℝ≥0} (hF : Measurable F) (hG : Measurable G) (k u v : ℕ) :
    Measurable fun θ => cellWeight r s (F θ) (G θ) k u v := by
  unfold cellWeight extensionWeight
  fun_prop

theorem marked_marginal {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (E : Set Θ)
    (r s : ℝ≥0) {F G : Θ → ℝ≥0} (hF : Measurable F) (hG : Measurable G) (k : ℕ) :
    (∑' u, ∑' v, ∫⁻ θ in E, cellWeight r s (F θ) (G θ) k u v ∂μ) =
      ∫⁻ θ in E, markMass r s (F θ) (G θ) k ∂μ := by
  have hm := measurable_cellWeight r s hF hG k
  simp_rw [← lintegral_tsum (fun v => (hm _ v).aemeasurable)]
  rw [← lintegral_tsum (fun u => (Measurable.ennreal_tsum (fun v => hm u v)).aemeasurable)]
  simp_rw [cellWeight_marginal]

end GameUniqueness.Poissonization
