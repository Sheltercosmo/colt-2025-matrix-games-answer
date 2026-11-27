import MatrixGames.UniquenessFromVertexProfiles
import MatrixGames.CandidatePoolCoverage
import MatrixGames.JointLimitsForAllAtomicMasses

/-! Actual finite-variance matrix games have unique optimal strategies with
exponentially high probability. The two unique supports have the same size. -/
namespace GameUniqueness.ExactOptimalStrategies
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport

/-- Every positive board size is covered, including dimensions below the
localization threshold, by constants depending on the fixed entry law. -/
theorem exponential_unique_equal_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) :
    ∃ c>0, ∃ C>0, ∀ N : ℕ, 0<N →
      (law μ N N).real (badSupportBoards N)≤C*exp (-c*N) := by
  let σ := sqrt (∫ x : ℝ,x^2 ∂μ)
  have hσ : 0<σ := sqrt_pos.mpr hv
  have var : (∫ x : ℝ,x^2 ∂μ)=σ^2 := (sq_sqrt hv.le).symm
  have geom := FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var
  exact ProfileUniqueness.of_ready μ sym h₂ hv geom (UnconditionalAtomicLimits.profile_of_second μ sym h₂)
    (ReadyGeometry.ready_boards μ sym h₂ hv geom (UnconditionalAtomicLimits.fixed_surplus μ sym h₂ σ hσ var))

theorem exponential_nonunique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) :
    ∃ c>0, ∃ C>0, ∀ N : ℕ, 0<N →
      (law μ N N).real (badBoards N)≤C*exp (-c*N) := by
  obtain ⟨c,hc,C,hC,H⟩ := exponential_unique_equal_support μ sym h₂ hv
  exact ⟨c,hc,C,hC,fun N hN => (measureReal_mono (badBoards_subset_badSupportBoards N)).trans (H N hN)⟩

end GameUniqueness.ExactOptimalStrategies
