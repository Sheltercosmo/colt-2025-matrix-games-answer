import MatrixGames.RectangularTieRankFormula
import MatrixGames.ExponentialZeroValueDecay

/-! The original iid rectangular board, with arbitrary aspect ratio. -/
namespace GameUniqueness.RectangularTie
open MeasureTheory Real

/-- For a fixed nondegenerate symmetric entry law with finite second moment
the exact zero-value probability decays exponentially in the shorter side. -/
theorem exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) :
    ∃ c>0, ∃ C>0, ∀ (m n : ℕ) (hm : 0<m) (hn : 0<n),
      (RectangularBand.iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} ≤
        C*exp (-c*(min m n:ℕ)) := by
  obtain ⟨c,hc,C,hC,H⟩ := ZeroValueDecay.singularity μ sym h₂ hv
  obtain ⟨t,ht,R⟩ := singularity_transfer μ sym C c hC hc H
  exact ⟨t,ht,8*C,by positivity,R⟩

end GameUniqueness.RectangularTie
