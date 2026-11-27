import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-! Finite trace growth of strict linear inequalities, including ties. -/
namespace GameUniqueness.EquilibriumCertificates.SignTraces
open scoped BigOperators
open Finset

variable {I F : Type*} [Fintype I] [Fintype F]
noncomputable section
open Classical in
/-- Positive coordinates of a linear readout of an arbitrary parameter vector. -/
def mask (v : I → F → ℝ) (x : F → ℝ) : Finset I :=
  univ.filter fun i => 0 < ∑ j, v i j * x j

open Classical in
def traces (v : I → F → ℝ) : Finset (Finset I) :=
  univ.filter fun s => ∃ x, mask v x = s

theorem mask_mem (v : I → F → ℝ) (x : F → ℝ) : mask v x ∈ traces v := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,x,rfl⟩

open Classical in
/-- Shattering a collection forces its coefficient vectors to be independent. -/
theorem independent_of_shattered (v : I → F → ℝ) (s : Finset I)
    (hs : (traces v).Shatters s) : LinearIndependent ℝ (fun i : s => v i.val) := by
  classical
  have posImpossible (g : s → ℝ) (zero : ∑ i : s, g i • v i.val = 0) (a : s) : ¬ 0 < g a := by
    intro ha
    let t := s.attach.filter fun i => 0 < g i
    let u := t.image Subtype.val
    have sub : u ⊆ s := by
      rintro i hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hi
      exact b.property
    obtain ⟨z,hz,eq⟩ := hs sub
    obtain ⟨x,rfl⟩ := (mem_filter.mp hz).2
    have sign (i : s) : 0 < ∑ j, v i.val j*x j ↔ 0 < g i := by
      have e := Finset.ext_iff.mp eq i.val
      simpa [mask,u,t,i.property] using e
    have sumzero : ∑ i : s, g i*(∑ j, v i.val j*x j) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [←mul_assoc,←Finset.sum_mul]
      have z := congrFun zero j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at z
      rw [z,zero_mul]
    have pos : 0 < ∑ i : s, g i*(∑ j, v i.val j*x j) := by
      apply Finset.sum_pos'
      · intro i _
        by_cases h : 0 < g i
        · exact (mul_pos h ((sign i).2 h)).le
        · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) (le_of_not_gt (fun z => h ((sign i).1 z)))
      · exact ⟨a,mem_univ _,mul_pos ha ((sign a).2 ha)⟩
    linarith
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have h₁ := posImpossible g h i
  have z : ∑ i : s, (-g i) • v i.val = 0 := by simp only [neg_smul,Finset.sum_neg_distrib,h,neg_zero]
  have h₂ := posImpossible (fun j => -g j) z i
  linarith

/-- A family of subsets of size at most k embeds in padded lists of length k. -/
theorem card_le_padded {A : Finset (Finset I)} {k : ℕ} (h : ∀ s ∈ A, s.card ≤ k) :
    A.card ≤ (Fintype.card I + 1)^k := by
  classical
  let encode (s : A) (i : Fin k) : Option I :=
    if z : i.val < s.val.card then
      some (((Fintype.equivFin s.val).symm ⟨i.val, by simpa using z⟩).val)
    else none
  have member (s : A) (a : I) : a ∈ s.val ↔ ∃ i, encode s i = some a := by
    constructor
    · intro ha
      let j := (Fintype.equivFin s.val) ⟨a,ha⟩
      have hj : j.val < s.val.card := by simpa using j.isLt
      let i : Fin k := ⟨j.val,lt_of_lt_of_le hj (h _ s.property)⟩
      refine ⟨i,?_⟩
      simp only [encode,i,hj,dif_pos,Option.some.injEq]
      change ((Fintype.equivFin s.val).symm ((Fintype.equivFin s.val) ⟨a,ha⟩)).val = a
      simp
    · rintro ⟨i,hi⟩
      unfold encode at hi
      split at hi
      next z => injection hi with hi; exact hi ▸ (((Fintype.equivFin s.val).symm ⟨i.val, by simpa using z⟩).property)
      next => contradiction
  have inj : Function.Injective encode := by
    intro s t e
    apply Subtype.ext
    ext a
    rw [member,member,e]
  simpa [Fintype.card_option] using Fintype.card_le_of_injective encode inj

/-- All strict test patterns, over the whole real parameter space. -/
theorem polynomial_growth (v : I → F → ℝ) :
    (traces v).card ≤ (Fintype.card I + 1)^(Fintype.card F) := by
  classical
  refine (card_le_card_shatterer _).trans (card_le_padded ?_)
  intro s hs
  have hi := (independent_of_shattered v s (mem_shatterer.mp hs)).fintype_card_le_finrank
  simpa using hi

end
end GameUniqueness.EquilibriumCertificates.SignTraces
