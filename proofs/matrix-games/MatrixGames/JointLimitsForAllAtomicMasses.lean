import MatrixGames.ColumnRegularizationProbability
import MatrixGames.OptimalVertexLatticeBounds

/-! Joint fluctuations, both variance constants, and all fixed positive
absolute value moments on the original iid boards. The entries may have
an arbitrary atomic component, including a purely discrete distribution. -/
namespace GameUniqueness.UnconditionalAtomicLimits
open MeasureTheory Filter Real Set ActualDeletion
open scoped Topology

theorem profile_of_second (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) : VertexLatticeBounds.profile μ := by
  let G := 4*(3+∫ x : ℝ,x^2 ∂μ)
  have hG : 1≤G := by
    dsimp [G]; linarith only [integral_nonneg (μ:=μ) (fun x : ℝ => sq_nonneg x)]
  have pG : 0<G := zero_lt_one.trans_le hG
  refine ⟨fun N => HeavyShellCover.good N 16 G,16,(2*G^2)*(3*G),by norm_num,by positivity,
    HeavyShellCover.fixed_cost μ VertexLatticeBounds.γ 16 G (by norm_num) hG,2,by norm_num,
    1/2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  apply (ColumnSignRegularization.good_tail (by omega : 0<N) μ sym h₂).trans_eq
  congr 2; ring

theorem rare (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) :
    ScreenedSurplus.rareStructuredSurplus μ :=
  VertexLatticeBounds.rare μ sym h₂ (var ▸ sq_pos_of_pos hσ)
    (FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var) (profile_of_second μ sym h₂)

theorem fixed_surplus (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) :
    SurplusSupportVariance.fixedSurplus μ :=
  ScreenedSurplus.fixed_of_unresolved μ sym
    (RectangularDefect.ne_dirac_zero_of_second_pos μ (var ▸ sq_pos_of_pos hσ))
    (rare μ sym h₂ σ hσ var)

/-- For every fixed nondegenerate symmetric finite-variance payoff law,
the two original-game statistics have independent Gaussian limits. -/
theorem limits (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) :
    GameFluctuations.Limits μ σ :=
  ScreenedSurplus.limits_of_fixed μ sym h₂ σ hσ var (fixed_surplus μ sym h₂ σ hσ var)


/-- Two arbitrary Borel choices of support size on either optimal face
share their limiting standard Gaussian coordinate on the same board. -/
theorem selections (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (x y : (n : ℕ) → BothSupportFluctuations.Selection n) :
    Tendsto (fun n : ℕ => BothSupportFluctuations.tripleLaw μ (x n) (y n) σ)
      atTop (𝓝 BothSupportFluctuations.tripleTarget) :=
  AtomicSupportTransfer.selections_of_surplus μ sym h₂ σ hσ var
    (SurplusSupportVariance.small_of_fixed μ (fixed_surplus μ sym h₂ σ hσ var)) x y

end GameUniqueness.UnconditionalAtomicLimits
