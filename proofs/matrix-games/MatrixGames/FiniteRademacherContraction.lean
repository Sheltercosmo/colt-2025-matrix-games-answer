import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite-class contraction for the direction estimate. The sum runs over
all independent signs, so division by 2^r gives the corresponding expectation. -/
namespace GameUniqueness.Contraction
variable {T : Type*} [Fintype T] [Nonempty T]

noncomputable def peak (f : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f
private theorem attains (f : T → ℝ) : ∃ x, f x = peak f := by
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨x,hx.symm⟩
private theorem le_peak (f : T → ℝ) (x : T) : f x ≤ peak f :=
  Finset.le_sup' _ (Finset.mem_univ x)

theorem one_coordinate (a v : T → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ x y, |φ x-φ y| ≤ |x-y|) :
    peak (fun i => a i+φ (v i)) + peak (fun i => a i-φ (v i)) ≤
      peak (fun i => a i+v i) + peak (fun i => a i-v i) := by
  obtain ⟨x,hx⟩ := attains (fun i => a i+φ (v i))
  obtain ⟨y,hy⟩ := attains (fun i => a i-φ (v i))
  rw [← hx,← hy]
  have h := (le_abs_self (φ (v x)-φ (v y))).trans (hφ (v x) (v y))
  by_cases hc : v x ≥ v y
  · rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h
    have u := le_peak (fun i => a i+v i) x
    have l := le_peak (fun i => a i-v i) y
    linarith only [h,u,l]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hc))] at h
    have u := le_peak (fun i => a i+v i) y
    have l := le_peak (fun i => a i-v i) x
    linarith only [h,u,l]

noncomputable def signSum (a : T → ℝ) : List (T → ℝ) → ℝ
  | [] => peak a
  | v::tail => signSum (a+v) tail + signSum (a-v) tail

private theorem replace_before_tail (fs : List (T → ℝ)) (a v : T → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ x y, |φ x-φ y| ≤ |x-y|) :
    signSum (a+φ ∘ v) fs + signSum (a-φ ∘ v) fs ≤
    signSum (a+v) fs + signSum (a-v) fs := by
  induction fs generalizing a with
  | nil => exact one_coordinate a v φ hφ
  | cons u tail ih =>
    have p := ih (a+u)
    have m := ih (a-u)
    simp only [signSum]
    have pp (b : T → ℝ) : a+b+u=a+u+b := by abel
    have pm (b : T → ℝ) : a+b-u=a-u+b := by abel
    have mp (b : T → ℝ) : a-b+u=a+u-b := by abel
    have mm (b : T → ℝ) : a-b-u=a-u-b := by abel
    rw [pp,pm,mp,mm,pp,pm,mp,mm]
    linarith only [p,m]

theorem finite_contraction (a : T → ℝ) (vs : List (T → ℝ)) (φ : ℝ → ℝ)
    (hφ : ∀ x y, |φ x-φ y| ≤ |x-y|) :
    signSum a (vs.map (fun v => φ ∘ v)) ≤ signSum a vs := by
  induction vs generalizing a with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [List.map_cons,signSum]
    exact (add_le_add (ih _) (ih _)).trans (replace_before_tail vs a v φ hφ)

theorem absolute_contraction (a : T → ℝ) (vs : List (T → ℝ)) :
    signSum a (vs.map (fun v => abs ∘ v)) ≤ signSum a vs :=
  finite_contraction a vs abs abs_abs_sub_abs_le_abs_sub

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_peak (μ : Measure Ω) (f : T → Ω → ℝ)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => peak (fun i => f i x)) μ := by
  have eq : (fun x => peak (fun i => f i x)) = Finset.univ.sup' Finset.univ_nonempty f := by
    ext x
    exact (Finset.sup'_apply _ _ _).symm
  have meas : Measurable (fun x => peak (fun i => f i x)) := by
    rw [eq]
    exact Finset.measurable_sup' _ (fun i _ => hm i)
  apply (integrable_finset_sum Finset.univ (fun i _ => (hf i).norm)).mono' meas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨i,hi⟩ := attains (fun i => f i x)
  rw [← hi]
  exact Finset.single_le_sum (f := fun j => ‖f j x‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem peak_integral_le (μ : Measure Ω) (f : T → Ω → ℝ)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) μ) :
    peak (fun i => ∫ x, f i x ∂μ) ≤ ∫ x, peak (fun i => f i x) ∂μ := by
  obtain ⟨i,h⟩ := attains (fun i => ∫ x, f i x ∂μ)
  rw [← h]
  exact integral_mono (hf i) (integrable_peak μ f hm hf) (fun x => le_peak (fun j => f j x) i)

/-- Integrated pointwise symmetrization; y is an independent copy from the
same law. The finite test class can depend on the geometry but is fixed
before either draw. -/
theorem ghost_sample_at (μ : Measure Ω) [IsProbabilityMeasure μ] (f : T → Ω → ℝ)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) μ) (x : Ω) :
    peak (fun i => f i x - ∫ y, f i y ∂μ) ≤ ∫ y, peak (fun i => f i x-f i y) ∂μ := by
  have h := peak_integral_le μ (fun i y => f i x-f i y)
    (fun i => measurable_const.sub (hm i)) (fun i => (integrable_const _).sub (hf i))
  simpa only [integral_sub (integrable_const _) (hf _), integral_const, measureReal_univ_eq_one,
    one_smul] using h

end GameUniqueness.Contraction
