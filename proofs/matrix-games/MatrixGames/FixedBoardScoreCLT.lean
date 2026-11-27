import MatrixGames.FixedBoardLaplaceRecovery
import MatrixGames.BivariateLaplaceContinuity

/-! The unconditioned, fixed-square joint central limit theorem for the
support and fresh-constraint scores. -/
namespace GameUniqueness.PoissonBridge
open Set Filter MeasureTheory ActualSupport ActualDeletion
open scoped Topology BoundedContinuousFunction

theorem iid_mixed_score_tests (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h : (ℝ×ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, h z ∂mixedScores μ n) atTop (𝓝 (∫ z, h z ∂gaussianPair (1/2))) :=
  Curtiss.weak_of_laplace (mixedScores μ) (gaussianPair (1/2)) (mixedScores_integrable μ sym)
    (gaussian_pair_laplace_integrable _) (mixedScores_laplace μ sym) h

/-- On the genuine N-by-N board with iid symmetric atomless entries, the
two statistics (K + NF - N)/sqrt N and (K + NG - N)/sqrt N converge jointly
to independent centered Gaussians of variance 1/4. -/
theorem iid_fixed_score_tests (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h : (ℝ×ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ b, h (stateScores (n+1) (boardState μ b)) ∂law μ (n+1) (n+1)) atTop
      (𝓝 (∫ z, h z ∂gaussianPair (1/4))) :=
  fixed_board_of_mixed μ sym (iid_mixed_score_tests μ sym) h

noncomputable def boardScoreLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    ProbabilityMeasure (ℝ×ℝ) :=
  ⟨(law μ N N).map (fun b => stateScores N (boardState μ b)),
   isProbabilityMeasure_map ((measurable_stateScores N).comp (measurable_boardState μ N)).aemeasurable⟩

/-- Bundled weak convergence in the usual topology of probability laws. -/
theorem iid_fixed_score_clt (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    Tendsto (fun n : ℕ => boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro h
  apply (iid_fixed_score_tests μ sym h).congr' (.of_forall fun n => ?_)
  exact (integral_map ((measurable_stateScores _).comp (measurable_boardState μ _)).aemeasurable
    h.continuous.measurable.aestronglyMeasurable).symm

end GameUniqueness.PoissonBridge
