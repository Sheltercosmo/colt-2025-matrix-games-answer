import MatrixGames.EquilibriumCertificates.UnilateralDesign
import MatrixGames.EquilibriumCertificates.StrategyEnergy
import MatrixGames.EquilibriumCertificates.RoundedContrastDesign

/-! # Sharing baseline measurements across deviations

Light coordinates use their own payoff estimate and one common estimate of the
candidate payoff. A coordinate with mass greater than one half uses its direct
deviation. The assertions concern the unknown board; their tolerances and
their experimental cost are computed at the named board. -/

namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators
noncomputable section
variable {R C : Type*} [Fintype R] [Fintype C]
variable {A : R → C → ℝ} {ε : ℝ}

/-- Each side needs one common baseline tolerance. A minimum of the light
coordinates' slacks suffices for every light-coordinate check. -/
theorem exists_shared_slack {I : Type*} [Fintype I] (w s : I → ℝ)
    (hne : ∃ i, w i ≤ 1/2) :
    ∃ j, w j ≤ 1/2 ∧ ∀ i, w i ≤ 1/2 → s j ≤ s i := by
  classical
  let J := Finset.univ.filter (fun i => w i ≤ 1/2)
  have ne : J.Nonempty := by obtain ⟨i,hi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hm⟩ := J.exists_min_image s ne
  exact ⟨j,(Finset.mem_filter.mp hj).2,fun i hi => hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

/-- The common assertion and the individual assertions certify the same
recommendation against the true, possibly different, payoff matrix. -/
theorem good_of_named_assertions (x : StrictAnswer A ε) (hε : 0 < ε) (B : R → C → ℝ)
    (lightRow : ∀ i, x.p i ≤ 1/2 →
      |rowPay B x.q i - rowPay A x.q i| ≤ rowSlack A ε x.p x.q i / 4 ∧
      |baseline B x.p x.q - baseline A x.p x.q| ≤ rowSlack A ε x.p x.q i / 4)
    (heavyRow : ∀ i, 1/2 < x.p i → x.p i < 1 →
      |(rowPay B x.q i - baseline B x.p x.q) - (rowPay A x.q i - baseline A x.p x.q)| ≤
        rowSlack A ε x.p x.q i / 2)
    (lightCol : ∀ j, x.q j ≤ 1/2 →
      |colPay B x.p j - colPay A x.p j| ≤ colSlack A ε x.p x.q j / 4 ∧
      |baseline B x.p x.q - baseline A x.p x.q| ≤ colSlack A ε x.p x.q j / 4)
    (heavyCol : ∀ j, 1/2 < x.q j → x.q j < 1 →
      |(baseline B x.p x.q - colPay B x.p j) - (baseline A x.p x.q - colPay A x.p j)| ≤
        colSlack A ε x.p x.q j / 2) :
    Good B ε x.p x.q := by
  apply strict_good (A := B) (ε := ε) (StrictAnswer.mk x.p x.q x.rowStrategy x.colStrategy ?_ ?_) hε.le
  · intro i hi
    have hs := x.rowStrict i hi
    rcases le_or_gt (x.p i) (1/2) with hl|hl
    · obtain ⟨hr,hb⟩ := lightRow i hl
      have r := (abs_le.mp hr).2
      have b := (abs_le.mp hb).1
      unfold rowSlack at *
      linarith
    · have r := (abs_le.mp (heavyRow i hl hi)).2
      unfold rowSlack at *
      linarith
  · intro j hj
    have hs := x.colStrict j hj
    rcases le_or_gt (x.q j) (1/2) with hl|hl
    · obtain ⟨hc,hb⟩ := lightCol j hl
      have c := (abs_le.mp hc).1
      have b := (abs_le.mp hb).2
      unfold colSlack at *
      linarith
    · have c := (abs_le.mp (heavyCol j hl hj)).2
      unfold colSlack at *
      linarith

/-- The row and column rounding costs, two common baselines, and at most
two heavy-coordinate tests together cost at most six exposed footprints. -/
theorem shared_rounding_footprint {n m a b : ℕ} (ha : a ≤ n) (hb : b ≤ m) :
    n*b + m*a + 4*(a*b) ≤ 6*cellCount n m a b := by
  have h1 : m*a ≤ cellCount n m a b := Nat.le_add_right _ _
  have h2 : n*b ≤ cellCount n m a b := by
    calc
      _ = a*b + (n-a)*b := by rw [← Nat.add_mul, Nat.add_sub_of_le ha]
      _ ≤ _ := Nat.add_le_add_right ((Nat.mul_le_mul_left a hb).trans_eq (Nat.mul_comm a m)) _
  have h3 : a*b ≤ cellCount n m a b := (Nat.mul_le_mul_right b ha).trans h2
  omega

/-- Charge all light tests, a shared light baseline, and all direct heavy
tests to the normalized inverse-square margins of one side. -/
theorem shared_precision_charge {I : Type*} [Fintype I] (w s : I → ℝ) (j : I)
    (hj : w j ≤ 1/2) :
    (∑ i, if w i ≤ 1/2 then 16/(s i)^2 else
       if w i < 1 then 16*(1-w i)^2/(s i)^2 else 0) + 16/(s j)^2 ≤
       128 * (∑ i, if w i < 1 then (1-w i)^2/(s i)^2 else 0) := by
  classical
  let f i := if w i < 1 then (1-w i)^2/(s i)^2 else 0
  have fn i : 0 ≤ f i := by dsimp [f]; split <;> positivity
  have light i (h : w i ≤ 1/2) : 16/(s i)^2 ≤ 64*f i := by
    have lt : w i < 1 := by linarith
    rw [show f i = (1-w i)^2/(s i)^2 from if_pos lt, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith [sq_nonneg (w i-1/2)]
  have single i : (if w i ≤ 1/2 then 16/(s i)^2 else
       if w i < 1 then 16*(1-w i)^2/(s i)^2 else 0) ≤ 64*f i := by
    split
    · exact light i ‹_›
    · split
      · rename_i hi
        simp only [f,if_pos hi]
        rw [mul_div_assoc]
        linarith [fn i, div_nonneg (sq_nonneg (1-w i)) (sq_nonneg (s i))]
      · rename_i hi
        simp [f,hi]
  have sums := Finset.sum_le_sum (s := Finset.univ) (fun i _ => single i)
  rw [← Finset.mul_sum] at sums
  have baseline := (light j hj).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => fn i) (Finset.mem_univ j)) (by norm_num : (0:ℝ) ≤ 64))
  change _ ≤ 128 * ∑ i, f i
  linarith

end
end GameUniqueness.EquilibriumCertificates
