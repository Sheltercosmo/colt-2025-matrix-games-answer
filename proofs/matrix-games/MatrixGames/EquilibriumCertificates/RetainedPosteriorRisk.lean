import MatrixGames.EquilibriumCertificates.AdaptiveGaussianPosterior
import MatrixGames.EquilibriumCertificates.PosteriorInvalidation

/-! # Invalidation of one recommendation after a Gaussian record

The channel law below is the posterior from Bayes' theorem for the stopped
experiment. Retained inverse-square margin mass forces posterior invalidity,
up to the posterior probability of an excessive shift of the common payoff. -/

namespace GameUniqueness.EquilibriumCertificates
open MeasureTheory Set Real
open MatrixGames.EquilibriumCertificates
open scoped BigOperators ENNReal
noncomputable section
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]

theorem retained_record_invalidation (A : R → C → ℝ) (ε : ℝ) (p : R → ℝ)
    {q : C → ℝ} (hq : IsStrategy q) (xs : List (R × ℝ)) (J : Finset R) (d : R → ℝ)
    {r h L : ℝ} (hr : 0 < r) (hh : 0 < h) (hL : 0 ≤ L)
    (margins : ∀ i ∈ J, r ≤ d i ∧ rowSlack A ε p q i ≤ d i)
    (scale : ∀ i ∈ J, 1 ≤ h*(d i)^2)
    (counts : ∀ i ∈ J, (recordCount xs i:ℝ)*(d i)^2 ≤ L/500)
    (scores : ∀ i ∈ J, |recordSum xs i| * d i ≤ L/500)
    (evidence : ∀ i ∈ J, spikeSlabEvidence h (recordCount xs i) (recordSum xs i) ≤ exp (L/50)) :
    1-exp (-(exp (-L/20)*shiftIntervalConstant/h * ∑ i ∈ J, 1/(d i)^2)) ≤
      (recordPosterior h xs).real {θ | ¬ Good (shiftRows A θ) ε p q} +
      (recordPosterior h xs).real {θ | r < ∑ i, p i * θ i} := by
  classical
  let ν (i : R) := rowPosterior h (recordCount xs i) (recordSum xs i)
  haveI (i : R) : IsProbabilityMeasure (ν i) :=
    rowPosterior_probability hh _ _ (no_data_zero_sum xs i)
  let I (i : R) : Set ℝ := if i ∈ J then Icc (3*d i) (4*d i) else ∅
  let weight (i : R) := if i ∈ J then exp (-L/20)*(shiftIntervalConstant/(h*(d i)^2)) else 0
  have meas i : MeasurableSet (I i) := by dsimp [I]; split <;> measurability
  have bound (i : R) : weight i ≤ (ν i).real (I i) := by
    by_cases hi : i ∈ J
    · simpa [weight,ν,I,hi] using rowPosterior_interval (hr.trans_le (margins i hi).1)
        (scale i hi) (no_data_zero_sum xs i) hL (counts i hi) (scores i hi) (evidence i hi)
    · simp [weight,I,hi]
  have cross i u (hu : u ∈ I i) : rowSlack A ε p q i + r < u := by
    by_cases hi : i ∈ J
    · simp only [I,if_pos hi,Set.mem_Icc] at hu
      have m := margins i hi
      linarith [hu.1]
    · simp [I,hi] at hu
  have total : ∑ i, weight i = exp (-L/20)*shiftIntervalConstant/h * ∑ i ∈ J, 1/(d i)^2 := by
    simp only [weight, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← total]
  exact product_shift_invalidation A ε r p hq ν I meas weight bound cross

end
end GameUniqueness.EquilibriumCertificates
