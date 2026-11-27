import MatrixGames.EquilibriumCertificates.FinitePriorThreshold
import MatrixGames.EquilibriumCertificates.BoundedPriorApproximation

/-! # An executable price test for the computed finite-prior formula -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel AdaptiveExperiment.FiniteChannel.PaidFeedback
  AdaptiveExperiment.OracleBudget BlockContrast EnvironmentPrior
open scoped ENNReal
variable {n m : ℕ} [NeZero n] [NeZero m] {η ε δ e f : ℚ}

/-- Decide whether the supremum over the planned list of genuine alternatives is at most a
specified rational price. Matrix entries and the accuracy parameters are inputs to the test. -/
def boundedPriorTest (A : Fin n → Fin m → ℚ) (η ε δ e f : ℚ) : Bool :=
  let g := compute n m η ε δ e
  let W := Finset.Icc (-(g.windowBins:ℤ)) (g.windowBins:ℤ)
  let U := sweepLength n m g.backup
  let J := Fintype.card (Address (Cell n m) (↥W) g.horizon)
  let α := δ+3*g.γ
  let k := priorSize J n m (priorTolerance J U α e)
  decideListPrice η g.ξ W (fun a => A a.1 a.2) g.h g.r A ε α k U g.horizon f

theorem boundedPriorTest_correct (A : Fin n → Fin m → ℚ) (hp : 0<η) (ep : 0<ε) (dp : 0<δ)
    (ap : 0<e) (fp : 0≤f) :
    boundedPriorTest A η ε δ e f=true ↔
      (plannedList (fun i j => (A i j:ℝ)) hp ep dp ap).toReal ≤ (f:ℝ) := by
  let g := compute n m η ε δ e
  have b := compute_certified n m hp ep dp ap
  let W := Finset.Icc (-(g.windowBins:ℤ)) (g.windowBins:ℤ)
  let U := sweepLength n m g.backup
  let J := Fintype.card (Address (Cell n m) (↥W) g.horizon)
  let α := δ+3*g.γ
  let k := priorSize J n m (priorTolerance J U α e)
  have test := decideListPrice_iff hp b.ξpos W (fun a => A a.1 a.2) b.hpos b.rpos A ε α k U g.horizon fp
  let F := plannedList (fun i j => (A i j:ℝ)) hp ep dp ap
  change _ ↔ F.toReal ≤ _
  have fn : 0≤(f:ℝ) := Rat.cast_nonneg.mpr fp
  rw [← ENNReal.ofReal_le_ofReal_iff fn, ENNReal.ofReal_toReal (planned_list_finite _ hp ep dp ap)]
  exact test

end GameUniqueness.EquilibriumCertificates.OrderedRing
