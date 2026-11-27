import MatrixGames.AtomicProjectionBound
import MatrixGames.BinomialMaskWindow
import Mathlib.Combinatorics.SetFamily.LYM

/-! Exact point concentrations for independent symmetric entries via Sperner. -/

open MeasureTheory Set Finset
open scoped ENNReal BigOperators symmDiff

namespace GameUniqueness.AtomicBridge

variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def signedSum (x : C → ℝ) (s : Finset C) : ℝ :=
  ∑ i, if i ∈ s then x i else -x i

private theorem signedSum_eq (x : C → ℝ) (s : Finset C) :
    signedSum x s = 2*(∑ i ∈ s, x i) - ∑ i, x i := by
  have h (i : C) : (if i ∈ s then x i else -x i) = 2*(if i ∈ s then x i else 0)-x i := by
    split_ifs <;> ring
  simp only [signedSum,h,sum_sub_distrib,← mul_sum,← sum_filter]
  simp

/-- The sharp combinatorial atom bound for a Rademacher sum with arbitrary
nonzero signed coefficients. -/
theorem signed_level_count (x : C → ℝ) (hn : ∀ i, x i ≠ 0) (t : ℝ) :
    (univ.filter fun s : Finset C => signedSum x s = t).card ≤
      (Fintype.card C).choose (Fintype.card C / 2) := by
  classical
  let y := fun i => |x i|
  let B := univ.filter fun i => x i < 0
  let F := univ.filter fun s : Finset C => signedSum y s = t
  have ant : IsAntichain (· ⊆ ·) F.toSet := by
    intro s hs u hu hne hsub
    obtain ⟨i,hi,his⟩ := Finset.not_subset.mp (show ¬ u ⊆ s from fun H => hne (Finset.Subset.antisymm hsub H))
    have hsum := Finset.sum_lt_sum_of_subset hsub hi his (abs_pos.mpr (hn i))
      (fun j _ _ => abs_nonneg (x j))
    have h₁ := (mem_filter.mp hs).2
    have h₂ := (mem_filter.mp hu).2
    rw [signedSum_eq] at h₁ h₂
    change (∑ i ∈ s, y i) < ∑ i ∈ u, y i at hsum
    linarith
  apply le_trans _ ant.sperner
  apply Finset.card_le_card_of_injOn (fun s => s ∆ B)
  · intro s hs
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp hs).2]
    apply sum_congr rfl
    intro i _
    by_cases hx : x i < 0
    · by_cases hi : i ∈ s <;> simp [B,Finset.mem_symmDiff,hi,hx,y,abs_of_neg hx]
    · by_cases hi : i ∈ s <;> simp [B,Finset.mem_symmDiff,hi,hx,y,abs_of_nonneg (le_of_not_gt hx)]
  · intro s _ u _ h
    have H := congrArg (fun z : Finset C => z ∆ B) h
    simpa [symmDiff_assoc] using H

/-- Every nonzero atom of a symmetric scalar law is allowed. When zero has
mass zero, sign averaging gives the finite concentration bound with no error term. -/
theorem rowDot_sperner_full (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h0 : μ {0} = 0)
    (q : C → ℝ) (hq : ∀ j, q j ≠ 0) (v : ℝ) :
    (2:ℝ≥0∞)^(Fintype.card C)*(Measure.pi fun _ : C => μ) {r | rowDot r q = v} ≤
      ((Fintype.card C).choose (Fintype.card C / 2) : ℕ) := by
  classical
  let P := Measure.pi fun _ : C => μ
  let D : Set (C → ℝ) := {r | rowDot r q = v}
  have hD : MeasurableSet D := by
    apply measurableSet_eq_fun _ measurable_const
    apply Finset.measurable_sum
    exact fun j _ => (measurable_pi_apply j).mul measurable_const
  let f (s : Finset C) (r : C → ℝ) := fun i => if i ∈ s then r i else -r i
  have hp (s : Finset C) : MeasurePreserving (f s) P P := by
    apply BandLaw.preserve_coordinates μ (fun j x => if j ∈ s then x else -x)
    intro j
    by_cases hj : j ∈ s
    · simp only [if_pos hj]
      exact MeasurePreserving.id _
    · simpa only [if_neg hj] using sym
  have hnull (i : C) : ∀ᵐ r ∂P, r i ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using Measure.pi_eval_preimage_null (fun _ : C => μ) (i := i) h0
  let E := fun s => f s ⁻¹' D
  have hm (s) : MeasurableSet (E s) := (hp s).measurable hD
  have he (s) : P (E s) = P D := (hp s).measure_preimage hD.nullMeasurableSet
  have count : ∀ᵐ r ∂P, (∑ s, (E s).indicator (fun _ => (1:ℝ≥0∞)) r) ≤
      ((Fintype.card C).choose (Fintype.card C / 2) : ℕ) := by
    filter_upwards [ae_all_iff.mpr hnull] with r hr
    have eqv (s : Finset C) : r ∈ E s ↔ signedSum (fun j => r j*q j) s = v := by
      change (∑ j, (if j ∈ s then r j else -r j)*q j) = v ↔ _
      simp [signedSum,ite_mul]
    have hc := signed_level_count (fun j => r j*q j) (fun j => mul_ne_zero (hr j) (hq j)) v
    apply le_trans _ (Nat.cast_le.mpr hc)
    simp only [Set.indicator_apply,eqv,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
      le_refl]
  calc
    _ = ∑ s : Finset C, P (E s) := by simp [he,nsmul_eq_mul,D,P]
    _ = ∫⁻ r, ∑ s, (E s).indicator (fun _ => (1:ℝ≥0∞)) r ∂P := by
      rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm i))]
      exact sum_congr rfl fun s _ => (lintegral_indicator_one (hm s)).symm
    _ ≤ _ := (lintegral_mono_ae count).trans_eq (by simp [P])

end GameUniqueness.AtomicBridge
