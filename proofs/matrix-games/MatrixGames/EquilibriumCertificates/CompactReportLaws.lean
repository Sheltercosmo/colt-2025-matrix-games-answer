import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Compact

/-! # Weak compactness of randomized reports on a compact answer space -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open MeasureTheory Set Filter Topology CompactlySupported
open scoped ENNReal
noncomputable section
variable {O : Type*} [TopologicalSpace O] [T2Space O] [CompactSpace O] [MeasurableSpace O] [BorelSpace O]

/-- A family of possibly continuous randomized reports always has a weak
cluster law along an ultrafilter. The limiting positive integral functional
is represented by an actual Borel probability measure on the report space. -/
theorem compact_report_laws : CompactSpace (ProbabilityMeasure O) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun F _ => ?_⟩
  let J (f : C_c(O,ℝ)) (p : ProbabilityMeasure O) := ∫ x, f x ∂(p:Measure O)
  let b (f : C_c(O,ℝ)) := ‖BoundedContinuousFunction.mkOfCompact f.toContinuousMap‖
  have bounded (f : C_c(O,ℝ)) (p : ProbabilityMeasure O) : J f p∈Icc (-b f) (b f) := by
    have h : ∀ᵐ x ∂(p:Measure O), ‖f x‖≤b f :=
      Eventually.of_forall fun x => (BoundedContinuousFunction.mkOfCompact f.toContinuousMap).norm_coe_le_norm x
    simpa only [J,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one,abs_le,mem_Icc] using norm_integral_le_of_norm_le_const h
  let term (f : C_c(O,ℝ)) (p : ProbabilityMeasure O) : Icc (-b f) (b f) := ⟨J f p,bounded f p⟩
  let v (f : C_c(O,ℝ)) : ℝ := (F.map (term f)).lim
  have lim (f : C_c(O,ℝ)) : Tendsto (J f) F (𝓝 (v f)) := by
    have h : Tendsto (term f) F (𝓝 (F.map (term f)).lim) := (F.map (term f)).le_nhds_lim
    exact continuous_subtype_val.continuousAt.tendsto.comp h
  let L : C_c(O,ℝ)→ₗ[ℝ]ℝ := {
    toFun := v
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (lim (f+g))
      have eq : J (f+g)=fun p => J f p+J g p := by
        funext p
        exact integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
          (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
      rw [eq]; exact (lim f).add (lim g)
    map_smul' := by
      intro c f
      apply tendsto_nhds_unique (lim (c • f))
      have eq : J (c • f)=fun p => c*(J f p) := by funext p; exact integral_const_mul c _
      rw [eq]; exact tendsto_const_nhds.mul (lim f) }
  have positive : ∀ f,0≤f → 0≤L f := fun f hf =>
    ge_of_tendsto' (lim f) fun p => integral_nonneg fun x => hf x
  let M := RealRMK.rieszMeasure positive
  let one : C_c(O,ℝ) := CompactlySupportedContinuousMap.ContinuousMap.liftCompactlySupported (ContinuousMap.const O (1:ℝ))
  have val : L one=1 := by
    apply tendsto_nhds_unique (lim one)
    have eq : J one=fun _ => 1 := by funext p; change (∫ _ : O, (1:ℝ) ∂(p:Measure O))=1; simp
    rw [eq]; exact tendsto_const_nhds
  have mass : M univ=1 := by
    have eq := (RealRMK.integral_rieszMeasure positive one).trans val
    change (∫ _ : O,(1:ℝ) ∂M)=1 at eq
    simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,ENNReal.toReal_eq_one_iff] using eq
  let p : ProbabilityMeasure O := ⟨M,⟨mass⟩⟩
  refine ⟨p,mem_univ _,?_⟩
  change Tendsto id F (𝓝 p)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C_c(O,ℝ) := CompactlySupportedContinuousMap.ContinuousMap.liftCompactlySupported f.toContinuousMap
  change Tendsto (J g) F (𝓝 (∫ x,g x ∂M))
  rw [show (∫ x,g x ∂M)=L g from RealRMK.integral_rieszMeasure positive g]
  exact lim g

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
