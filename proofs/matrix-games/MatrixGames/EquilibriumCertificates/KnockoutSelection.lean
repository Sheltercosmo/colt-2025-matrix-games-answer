import MatrixGames.EquilibriumCertificates.AdaptiveContrastBlocks
import Mathlib.Data.Nat.Log

/-! # Following a single optimal contestant through a knockout tournament -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- The estimates at stage h refer to the contestants surviving h stages.
Leaf k initially holds arm leaf(k), with repeated leaves allowed for padding. -/
def winner {I : Type*} (leaf : ℕ → I) (score : ℕ → ℕ → ℝ) : ℕ → ℕ → I
  | 0,k => leaf k
  | h+1,k => let z := if score h (2*k) < score h (2*k+1) then 2*k+1 else 2*k
             winner leaf score h z

def parent (i h : ℕ) := i/2^h

theorem parent_succ (i h : ℕ) : parent i (h+1) = parent i h / 2 := by simp [parent,pow_succ,Nat.div_div_eq_div_mul]

/-- Only the estimated payoffs in the ancestral match of one fixed leaf
are needed at each round, even if unrelated estimates have arbitrary errors. -/
theorem path_loss {I : Type*} (leaf : ℕ → I) (score : ℕ → ℕ → ℝ) (pay : I → ℝ) (a : ℕ → ℝ)
    (anchor h : ℕ) (good : ∀ g<h,∀ b : Fin 2,
      |score g (2*parent anchor (g+1)+b.val)-pay (winner leaf score g (2*parent anchor (g+1)+b.val))|≤a g) :
    pay (leaf anchor) ≤ pay (winner leaf score h (parent anchor h)) + ∑ g∈Finset.range h,2*a g := by
  induction h with
  | zero => simp [parent,winner]
  | succ h ih =>
    have old := ih (fun g lt => good g (Nat.lt_succ_of_lt lt))
    let k := parent anchor (h+1)
    let W j := pay (winner leaf score h j)
    have even := abs_le.mp (good h (Nat.lt_succ_self _) 0)
    have odd := abs_le.mp (good h (Nat.lt_succ_self _) 1)
    change -a h ≤ score h (2*k+0)-W (2*k+0) ∧ score h (2*k+0)-W (2*k+0) ≤ a h at even
    change -a h ≤ score h (2*k+1)-W (2*k+1) ∧ score h (2*k+1)-W (2*k+1) ≤ a h at odd
    simp only [Nat.add_zero] at even
    have eq : parent anchor h = 2*k ∨ parent anchor h=2*k+1 := by dsimp [k]; rw [parent_succ]; omega
    have cost : W (parent anchor h) ≤ pay (winner leaf score (h+1) k)+2*a h := by
      change _ ≤ W (if score h (2*k) < score h (2*k+1) then 2*k+1 else 2*k)+_
      by_cases lt : score h (2*k)<score h (2*k+1)
      · rw [if_pos lt]; rcases eq with e|e <;> rw [e] <;> linarith only [even.1,even.2,odd.1,odd.2,lt]
      · rw [if_neg lt]; rcases eq with e|e <;> rw [e] <;> linarith only [even.1,even.2,odd.1,odd.2,le_of_not_gt lt]
    rw [Finset.sum_range_succ]
    change pay (leaf anchor) ≤ pay (winner leaf score (h+1) k)+_
    change pay (leaf anchor) ≤ W (parent anchor h)+_ at old
    linarith only [old,cost]

/-- Probabilistic form: sum the failure risks only along the two ancestral
contestants at each round. The anchor and all previous winners may be random. -/
theorem loss_probability {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (leaf : ℕ → I) (score : Ω → ℕ → ℕ → ℝ) (pay : Ω → I → ℝ) (anchor : Ω → ℕ)
    (H : ℕ) (a ρ : ℕ → ℝ) (risk : ∀ h : Fin H,∀ b : Fin 2, μ.real {ω |
      let j := 2*parent (anchor ω) (h.val+1)+b.val
      a h < |score ω h j-pay ω (winner leaf (score ω) h j)|} ≤ ρ h) :
    μ.real {ω | pay ω (winner leaf (score ω) H (parent (anchor ω) H)) + ∑ h∈Finset.range H, 2*a h <
      pay ω (leaf (anchor ω))} ≤ ∑ h : Fin H,2*ρ h := by
  let F (z : Fin H × Fin 2) := {ω | let j := 2*parent (anchor ω) (z.1.val+1)+z.2.val
                                    a z.1 < |score ω z.1 j-pay ω (winner leaf (score ω) z.1 j)|}
  have sub : {ω | pay ω (winner leaf (score ω) H (parent (anchor ω) H)) + ∑ h∈Finset.range H, 2*a h <
      pay ω (leaf (anchor ω))} ⊆ ⋃ z,F z := by
    intro ω failure
    by_contra avoiding
    push_neg at avoiding
    apply (not_lt_of_ge (path_loss leaf (score ω) (pay ω) a (anchor ω) H ?_)) failure
    intro g lt b
    exact le_of_not_gt (fun exceed => avoiding (Set.mem_iUnion.mpr ⟨(⟨g,lt⟩,b),exceed⟩))
  have hh := (measureReal_mono (μ:=μ) sub).trans ((measureReal_iUnion_fintype_le F).trans
    (Finset.sum_le_sum (fun z _ => risk z.1 z.2)))
  simpa [Fintype.sum_prod_type,two_mul] using hh

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout

