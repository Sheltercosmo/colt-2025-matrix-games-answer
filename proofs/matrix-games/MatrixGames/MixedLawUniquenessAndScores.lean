import MatrixGames.SignedSubgameReduction
import MatrixGames.PositiveSubgameScreening
import MatrixGames.MixedLawScoreCLT
import MatrixGames.ValueDistributionFromScores

/-! Exact uniqueness on the original board for every symmetric iid entry
law with positive diffuse mass. Bounds may depend on the fixed law. -/
namespace GameUniqueness.MixedGeneral
open MeasureTheory Filter Set AtomicBridge MixedUniqueness ActualDeletion PoissonBridge
open scoped Topology ENNReal

theorem exponential_strong (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ)
    (ha : (atomMass μ).toReal/2 < a) (ha' : a < 1/2) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0<N →
      (law μ N N).real (strongBoard N a)ᶜ ≤ C*Real.exp (-c*N) := by
  have hd : (atomMass μ).toReal < 1 := by linarith
  have hpos : 0 < a := (div_nonneg ENNReal.toReal_nonneg zero_le_two).trans_lt ha
  apply exponential_strong_of_long μ sym a hpos ha'
  exact long_of_positive μ sym a ha hd (positive_long_exponential μ sym a ha hd)

theorem exponential_unique_equal_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0<N →
      (law μ N N).real (badSupportBoards N) ≤ C*Real.exp (-c*N) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show (atomMass μ).toReal/2 < 1/2 by linarith)
  obtain ⟨c,hc,C,hC,H⟩ := exponential_strong μ sym a ha ha'
  refine ⟨c,hc,C,hC,fun N hN => (measureReal_mono ?_).trans (H N hN)⟩
  exact fun _ hb hg => hb (strong_unique hg)

/-- The failure event means at least one player has two distinct optimal
probability vectors. It is measurable; the square has its original law. -/
theorem exponential_nonunique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0<N →
      (law μ N N).real (badBoards N) ≤ C*Real.exp (-c*N) := by
  obtain ⟨c,hc,C,hC,H⟩ := exponential_unique_equal_support μ sym hd
  exact ⟨c,hc,C,hC,fun N hN => (measureReal_mono (badBoards_subset_badSupportBoards N)).trans (H N hN)⟩

theorem fixed_scores (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) :
    Tendsto (fun n : ℕ => boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ))) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show (atomMass μ).toReal/2 < 1/2 by linarith)
  exact fixed_score_clt_of_strong μ sym hd a ((div_nonneg ENNReal.toReal_nonneg zero_le_two).trans_lt ha)
    (exponential_strong μ sym a ha ha')

theorem value_cdf_of_threshold (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) (y m : ℝ)
    (local_expansion : ∀ δ > 0, Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
        {z | δ ≤ |ScoreInversion.threshold μ z y-m|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | ScoreInversion.scaledValue z ≤ y})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 (1/2)).real (Iic m))) :=
  ScoreInversion.value_cdf_of_scores_threshold μ (fixed_scores μ sym hd) y m local_expansion

end GameUniqueness.MixedGeneral
