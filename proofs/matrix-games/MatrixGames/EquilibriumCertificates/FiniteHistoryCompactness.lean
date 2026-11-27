import MatrixGames.EquilibriumCertificates.CompactReportLaws
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Semicontinuous

/-! # Compactness of randomized public-history policies

A single private draw specifies a complete contingent plan. Every path
probability is a product of its environment likelihood and the mass of a
cylinder of plans. Open output-error sets and finitely specified queries
produce open cylinders. This gives a finite-subfamily feasibility criterion
even with infinitely many observations and alternative environments. -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section

theorem open_report_mass_lsc {Z : Type*} [TopologicalSpace Z] [PseudoMetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {U : Set Z} (hu : IsOpen U) :
    LowerSemicontinuous fun p : ProbabilityMeasure Z => (p:Measure Z) U := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  refine lowerSemicontinuous_iff_le_liminf.mpr fun p => ?_
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs:=id) (tendsto_id (x:=𝓝 p)) hu

/-- Countably many nonnegative cylinder charges give closed upper constraints
on the law of the contingent plan. The statement also permits a finite or
an arbitrary index type. -/
theorem finite_history_feasibility {Z Θ H : Type*} [TopologicalSpace Z] [T2Space Z]
    [PseudoMetrizableSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (cyl : Θ→H→Set Z) (openCyl : ∀ θ h,IsOpen (cyl θ h))
    (w : Θ→H→ℝ≥0∞) (finite : ∀ θ h,w θ h≠⊤) (budget : Θ→ℝ≥0∞) :
    (∃ p : ProbabilityMeasure Z, ∀ θ,(∑' h,w θ h*(p:Measure Z) (cyl θ h))≤budget θ) ↔
      ∀ D : Finset Θ, ∃ p : ProbabilityMeasure Z, ∀ θ∈D,(∑' h,w θ h*(p:Measure Z) (cyl θ h))≤budget θ := by
  constructor
  · rintro ⟨p,h⟩ D; exact ⟨p,fun θ _ => h θ⟩
  · intro localSolvers
    letI : CompactSpace (ProbabilityMeasure Z) := compact_report_laws
    let K (θ : Θ) := {p : ProbabilityMeasure Z | (∑' h,w θ h*(p:Measure Z) (cyl θ h))≤budget θ}
    have closed (θ : Θ) : IsClosed (K θ) := by
      change IsClosed ((fun p : ProbabilityMeasure Z => ∑' h,w θ h*(p:Measure Z) (cyl θ h)) ⁻¹' Iic (budget θ))
      apply LowerSemicontinuous.isClosed_preimage
      refine lowerSemicontinuous_tsum fun h => ?_
      exact (ENNReal.continuous_const_mul (finite θ h)).comp_lowerSemicontinuous
        (open_report_mass_lsc (openCyl θ h)) (fun _ _ le => mul_le_mul_left' le _)
    have sol := isCompact_univ.inter_iInter_nonempty K closed (fun D => by
      obtain ⟨p,hp⟩ := localSolvers D
      exact ⟨p,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hp i hi⟩)
    obtain ⟨p,_,hp⟩ := sol
    exact ⟨p,fun i => mem_iInter.mp hp i⟩

variable {Q Y O : Type*} [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O]
abbrev PublicHistory (Q Y : Type*) := List (Q×Y)
abbrev Plan (Q Y O : Type*) := PublicHistory Q Y→O⊕Q

/-- A path requires a specific query at each proper prefix and an action in
the specified set at its last history. -/
def pathCylinder (h : PublicHistory Q Y) (U : Set (O⊕Q)) : Set (Plan Q Y O) :=
  {p | (∀ j : Fin h.length, p (h.take j.val)=.inr (h.get j).1) ∧ p h∈U}

theorem pathCylinder_open (h : PublicHistory Q Y) {U : Set (O⊕Q)} (hu : IsOpen U) :
    IsOpen (pathCylinder h U) := by
  have eq : pathCylinder h U=(⋂ j : Fin h.length, (fun p : Plan Q Y O => p (h.take j.val)) ⁻¹'
      (Sum.inr '' ({(h.get j).1} : Set Q))) ∩ (fun p : Plan Q Y O => p h) ⁻¹' U := by
    ext p; simp [pathCylinder]
  rw [eq]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite; intro j
    exact (isOpenMap_inr _ (isOpen_discrete _)).preimage (continuous_apply (h.take j.val))
  · exact hu.preimage (continuous_apply h)

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
