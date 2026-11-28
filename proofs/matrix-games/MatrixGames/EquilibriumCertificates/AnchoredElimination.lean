import MatrixGames.EquilibriumCertificates.AdditivePayoffCertificate

/-! # Deterministic checks for anchored elimination

The estimates in these lemmas range over one realized confidence event. The lemmas
also evaluate the series that arises when fresh epochs have geometric failure tails.
-/

open scoped BigOperators

namespace GameUniqueness.EquilibriumCertificates.AnchoredElimination

/-- A maximizing action never falls more than two confidence radii behind a competitor. -/
theorem best_survives {best rival bestHat rivalHat h : ℝ}
    (best_ge : rival ≤ best) (hb : |bestHat - best| ≤ h)
    (hr : |rivalHat - rival| ≤ h) : rivalHat - bestHat ≤ 2*h := by
  linarith [(abs_le.mp hb).1, (abs_le.mp hr).2]

/-- A survivor has true gap at most four radii even if the best action is tied. -/
theorem survivor_gap {best value bestHat estimate h : ℝ}
    (hb : |bestHat - best| ≤ h) (hi : |estimate - value| ≤ h)
    (survives : bestHat - estimate ≤ 2*h) : best - value ≤ 4*h := by
  linarith [(abs_le.mp hb).1, (abs_le.mp hi).2]

/-- Reporting the empirical leader at the final scale incurs loss at most ε/8. -/
theorem empirical_leader_gap {best value bestHat estimate h ε : ℝ}
    (hb : |bestHat - best| ≤ h) (hi : |estimate - value| ≤ h)
    (leader : bestHat ≤ estimate) (radius : h ≤ ε/16) : best - value ≤ ε/8 := by
  linarith [(abs_le.mp hb).1, (abs_le.mp hi).2]

/-- Actual unilateral slacks when each selected anchor is within ε/8 of its best
action. The residual bounds refer to the same matrix in both inequalities. -/
theorem anchored_pair_slacks {R C : Type*} (A : R → C → ℝ) (row : R → ℝ)
    (col : C → ℝ) (bestRow chosenRow : R) (bestCol chosenCol : C) (ε : ℝ)
    (close : ∀ i j, |A i j - (row i + col j)| ≤ ε/8)
    (hr : row bestRow - row chosenRow ≤ ε/8)
    (hc : col chosenCol - col bestCol ≤ ε/8) :
    (∀ i, 5*ε/8 + (row bestRow - row i) ≤ ε - (A i chosenCol - A chosenRow chosenCol)) ∧
    (∀ j, 5*ε/8 + (col j - col bestCol) ≤ ε - (A chosenRow chosenCol - A chosenRow j)) := by
  constructor
  · intro i
    linarith [(abs_le.mp (close i chosenCol)).2, (abs_le.mp (close chosenRow chosenCol)).1]
  · intro j
    linarith [(abs_le.mp (close chosenRow j)).1, (abs_le.mp (close chosenRow chosenCol)).2]

/-- Acceptance by a one-sided paired test is sound on the stated confidence
event. A radius smaller than half the true slack ensures acceptance. -/
theorem paired_test {gain estimate radius ε : ℝ} (good : |estimate - gain| ≤ radius) :
    (estimate + radius ≤ ε → gain ≤ ε) ∧
    (2*radius ≤ ε - gain → estimate + radius ≤ ε) := by
  constructor <;> intro h <;> linarith [(abs_le.mp good).1, (abs_le.mp good).2]

/-- Replacing one omitted best arm by the selected arm changes the sum by at most
a factor two when the former charge is at most twice the latter. -/
theorem change_omitted_action {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (best chosen : I) (nonneg : ∀ i, 0 ≤ w i)
    (compare : w best ≤ 2*w chosen) :
    ∑ i ∈ Finset.univ.erase chosen, w i ≤ 2*∑ i ∈ Finset.univ.erase best, w i := by
  have pos : 0 ≤ ∑ i ∈ Finset.univ.erase best, w i :=
    Finset.sum_nonneg (fun i _ => nonneg i)
  by_cases same : chosen = best
  · subst chosen
    linarith
  · have mem : chosen ∈ Finset.univ.erase best := Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩
    have one := Finset.single_le_sum (f := w) (fun j _ => nonneg j) mem
    linarith [Finset.sum_erase_add Finset.univ w (Finset.mem_univ chosen),
      Finset.sum_erase_add Finset.univ w (Finset.mem_univ best)]

/-- The charge for the omitted action in the anchored gap formula is stable
when the selected action is an ε/8-approximate winner. -/
theorem selected_gap_charges {I : Type*} [Fintype I] [DecidableEq I]
    (gap : I → ℝ) (best chosen : I) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ i, 0 ≤ gap i) (zeroGap : gap best = 0) (near : gap chosen ≤ ε/8) :
    ∑ i ∈ Finset.univ.erase chosen, 1/(ε+gap i)^2 ≤
      2*∑ i ∈ Finset.univ.erase best, 1/(ε+gap i)^2 := by
  apply change_omitted_action (fun i => 1/(ε+gap i)^2) best chosen (fun _ => by positivity)
  simp only [zeroGap, add_zero]
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (sq_pos_of_pos hε) (sq_pos_of_pos (add_pos_of_pos_of_nonneg hε (hgap chosen)))).mpr
  have bound : (ε+gap chosen)^2 ≤ (9*ε/8)^2 :=
    pow_le_pow_left₀ (add_nonneg hε.le (hgap chosen)) (by linarith) 2
  nlinarith [sq_nonneg ε]

/-- The total inverse-square cost of validating the chosen action is at most
eight times the anchored gap charge with any fixed best action omitted.
The constant allows half the additive slack at every competitor. -/
theorem validation_charge {I : Type*} [Fintype I] [DecidableEq I]
    (gap slack : I → ℝ) (best chosen : I) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ i, 0 ≤ gap i) (zeroGap : gap best = 0) (near : gap chosen ≤ ε/8)
    (hs : ∀ i, (ε+gap i)/2 ≤ slack i) :
    ∑ i ∈ Finset.univ.erase chosen, 1/(slack i)^2 ≤
      8*∑ i ∈ Finset.univ.erase best, 1/(ε+gap i)^2 := by
  have coeff (i : I) : 1/(slack i)^2 ≤ 4*(1/(ε+gap i)^2) := by
    have pos : 0 < (ε+gap i)/2 := by linarith [hgap i]
    have denom := pow_le_pow_left₀ pos.le (hs i) 2
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (sq_pos_of_pos (pos.trans_le (hs i)))
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg hε (hgap i)))).mpr
    nlinarith only [denom]
  have sum := Finset.sum_le_sum (s := Finset.univ.erase chosen) (fun i _ => coeff i)
  rw [← Finset.mul_sum] at sum
  linarith [selected_gap_charges gap best chosen hε hgap zeroGap near]

/-- Doubling each epoch's cap while its chance of being reached falls as
(1/8)^k contributes exactly 4/3 of the initial epoch cap in the tail bound. -/
theorem geometric_epoch_budget (cap : ℝ) :
    ∑' k : ℕ, (cap * 2^k) * (1/8:ℝ)^k = (4/3)*cap := by
  have h (k : ℕ) : (cap * 2^k) * (1/8:ℝ)^k = cap * (1/4:ℝ)^k := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  simp only [h, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)]
  ring

end GameUniqueness.EquilibriumCertificates.AnchoredElimination
