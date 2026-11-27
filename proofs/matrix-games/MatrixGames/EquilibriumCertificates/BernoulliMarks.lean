import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ENNReal.Operations

/-! Finite independent Bernoulli marks on the cells of a game. -/
namespace GameUniqueness.EquilibriumCertificates.BernoulliMarks
open scoped BigOperators ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def weight (ρ : ℝ≥0∞) (S : Finset I) := ρ ^ S.card * (1-ρ) ^ Sᶜ.card

theorem normalized (ρ : ℝ≥0∞) (hρ : ρ ≤ 1) : ∑ S : Finset I, weight ρ S = 1 := by
  have h := Fintype.prod_add (ι:=I) (fun _ => ρ) (fun _ => 1-ρ)
  simpa [weight, add_tsub_cancel_of_le hρ] using h.symm

theorem avoid (ρ : ℝ≥0∞) (hρ : ρ ≤ 1) (U : Finset I) :
    (∑ S : Finset I, if Disjoint S U then weight ρ S else 0) = (1-ρ)^U.card := by
  let f := fun i : I => if i ∈ U then (0:ℝ≥0∞) else ρ
  let g := fun _ : I => 1-ρ
  have term (S : Finset I) :
      (∏ i ∈ S, f i) * ∏ i ∈ Sᶜ, g i = if Disjoint S U then weight ρ S else 0 := by
    by_cases hd : Disjoint S U
    · have hs (i) (hi : i ∈ S) : i ∉ U := Finset.disjoint_left.mp hd hi
      rw [if_pos hd]
      have h : (∏ i ∈ S, f i) = ∏ _i ∈ S, ρ := Finset.prod_congr rfl (fun i hi => if_neg (hs i hi))
      simp [weight,h,g]
    · obtain ⟨i,hi,hu⟩ := Finset.not_disjoint_iff.mp hd
      have hzero := Finset.prod_eq_zero hi (show f i = 0 from if_pos hu)
      simp [hzero,hd]
  have each (i) : f i + g i = if i ∈ U then 1-ρ else 1 := by
    by_cases hi : i ∈ U <;> simp [f,g,hi,add_tsub_cancel_of_le hρ]
  have h := Fintype.prod_add f g
  simp_rw [term,each] at h
  simpa [Finset.prod_ite] using h.symm

theorem hit (ρ : ℝ≥0∞) (hρ : ρ ≤ 1) (U : Finset I) :
    (∑ S : Finset I, if ¬Disjoint S U then weight ρ S else 0) = 1-(1-ρ)^U.card := by
  have full : (∑ S : Finset I, if ¬Disjoint S U then weight ρ S else 0) +
      (∑ S : Finset I, if Disjoint S U then weight ρ S else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← normalized (I:=I) ρ hρ]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hd : Disjoint S U <;> simp [hd]
  rw [avoid ρ hρ] at full
  have hf : (1-ρ)^U.card ≠ ⊤ := ENNReal.pow_ne_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  exact (ENNReal.eq_sub_of_add_eq hf full)

theorem inclusion (ρ : ℝ≥0∞) (hρ : ρ ≤ 1) (a : I) :
    (∑ S : Finset I, if a ∈ S then weight ρ S else 0) = ρ := by
  simpa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hρ] using hit ρ hρ {a}

end GameUniqueness.EquilibriumCertificates.BernoulliMarks
