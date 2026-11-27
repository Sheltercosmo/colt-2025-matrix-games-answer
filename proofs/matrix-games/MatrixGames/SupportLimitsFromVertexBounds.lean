import MatrixGames.ScreenedConstraintSurplus
import MatrixGames.SurplusSupportVariance
import MatrixGames.GameFluctuations

/-! Reduction of the complete original-board fluctuation theorem to a
one-sided arithmetic estimate on actual optimal vertices. -/
namespace GameUniqueness.ScreenedSurplus
open MeasureTheory Set Filter AtomicBridge
open scoped Topology

/-- This condition makes no reference to perturbations, Gaussian limits,
support moments, or an enumeration of all possible bases. -/
def rareStructuredSurplus (μ : Measure ℝ) : Prop :=
  ∃ (a c : ℝ) (D : ℕ), a < 1/2 ∧ 0<c ∧ Real.log 8+1 ≤ D*c ∧
    ∃ C > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ n : ℕ in atTop, let N := n+1
      (iidColumns μ N).real (unresolved μ N D a c) ≤ C*Real.exp (-b*N)

/-- An estimate for all dense bad normals also suffices. -/
theorem rare_of_vertices (μ : Measure ℝ) [IsProbabilityMeasure μ] {a c : ℝ}
    (ha : a < 1/2) (hc : 0<c) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (bad : ∀ᶠ n : ℕ in atTop, let N := n+1
      (iidColumns μ N).real {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
        a*N ≤ ((support q).card:ℝ) ∧ Real.exp (-c*N) <
          (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v}} ≤ C*Real.exp (-b*N)) :
    rareStructuredSurplus μ := by
  obtain ⟨D,hD⟩ := exists_nat_ge ((Real.log 8+1)/c)
  refine ⟨a,c,D,ha,hc,(div_le_iff₀ hc).mp hD,C,hC,b,hb,?_⟩
  filter_upwards [bad] with n H
  let N := n+1
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  apply (measureReal_mono (μ:=iidColumns μ N) ?_ (measure_ne_top _ _)).trans H
  rintro A ⟨v,p,q,hp,hq,sz,_,atom⟩
  exact ⟨v,p,q,hp,hq,sz,atom⟩

theorem fixed_of_unresolved (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ≠Measure.dirac 0)
    (rare : rareStructuredSurplus μ) : SurplusSupportVariance.fixedSurplus μ := by
  obtain ⟨a,c,D,ha,hc,room,C,hC,b,hb,H⟩ := rare
  obtain ⟨T,hT,t,ht,E⟩ := exponential_of_unresolved μ sym nonzero ha hc D room hC hb H
  exact SurplusSupportVariance.of_eventually μ D T t hT ht E

theorem limits_of_fixed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (fixed : SurplusSupportVariance.fixedSurplus μ) :
    GameFluctuations.Limits μ σ := by
  have geom := FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var
  obtain ⟨_,mom,sd⟩ := AtomicValueCLT.value_limits μ sym h₂ σ hσ var geom
  exact ⟨AtomicSupportTransfer.actual_joint_of_surplus μ sym h₂ σ hσ var
    (SurplusSupportVariance.small_of_fixed μ fixed),SurplusSupportVariance.variance μ sym h₂ σ hσ var fixed,sd,mom⟩

/-- No assumption on the amount or type of atomic mass is required. -/
theorem limits_of_unresolved (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (rare : rareStructuredSurplus μ) :
    GameFluctuations.Limits μ σ :=
  limits_of_fixed μ sym h₂ σ hσ var (fixed_of_unresolved μ sym
    (RectangularDefect.ne_dirac_zero_of_second_pos μ (var ▸ sq_pos_of_pos hσ)) rare)

end GameUniqueness.ScreenedSurplus
