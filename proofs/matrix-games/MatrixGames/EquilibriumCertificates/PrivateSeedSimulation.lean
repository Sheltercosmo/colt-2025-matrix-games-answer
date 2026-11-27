import MatrixGames.EquilibriumCertificates.PrivateSeedMixtures
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # Simulating independent random seeds and standard Borel laws -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section

local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

private def inverseCDF (μ : Measure ℝ) (u : ℝ) := sInf {z | u≤cdf μ z}

private theorem inverse_le {μ : Measure ℝ} {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (x : ℝ) :
    inverseCDF μ u ≤ x ↔ u≤cdf μ x := by
  let S := {z | u≤cdf μ z}
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hu.1).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
  have ns : S.Nonempty := ⟨b,hb.le⟩
  have low : BddBelow S := ⟨a,fun y hy => le_of_not_gt (fun l => (not_le_of_gt ha) (hy.trans (monotone_cdf μ l.le)))⟩
  have atRight : ∀ᶠ y in 𝓝[>] (sInf S), u≤cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨w,hw,wy⟩ := exists_lt_of_csInf_lt ns hy
    exact hw.trans (monotone_cdf μ wy.le)
  have atQ := le_of_tendsto_of_tendsto tendsto_const_nhds
    (((cdf μ).right_continuous (sInf S)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) atRight
  exact ⟨fun xx => atQ.trans (monotone_cdf μ xx),fun ux => csInf_le low ux⟩

/-- One uniform private seed realizes every target probability law on ℝ. -/
theorem private_uniform_simulates_real (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ f : ℝ → ℝ, Measurable f ∧ seedLaw.map f=μ := by
  let f (u : ℝ) := if u∈Ioo (0:ℝ) 1 then inverseCDF μ u else 0
  have eq (x : ℝ) : f ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (cdf μ x)) ∪ (if 0≤x then (Ioo 0 1)ᶜ else ∅) := by
    ext u; by_cases hu : u∈Ioo (0:ℝ) 1 <;> by_cases hx : 0≤x <;>
      simp only [f,Set.mem_preimage,mem_Iic,mem_union,mem_inter_iff,mem_compl_iff,hu,hx,ite_true,ite_false,mem_empty_iff_false,true_and,false_and,not_true_eq_false,not_false_eq_true,or_false,false_or] <;> exact inverse_le hu _
  have mf : Measurable f := measurable_of_Iic fun x => by
    rw [eq]; split <;> exact (measurableSet_Ioo.inter measurableSet_Iic).union (by measurability)
  refine ⟨f,mf,?_⟩
  letI : IsProbabilityMeasure (seedLaw.map f) := isProbabilityMeasure_map mf.aemeasurable
  apply Measure.eq_of_cdf
  ext x
  have same : f ⁻¹' Iic x =ᵐ[seedLaw] Iic (cdf μ x) := by
    have hI : ∀ᵐ u ∂seedLaw, u∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have ne : ∀ᵐ u ∂seedLaw, u≠1 := by
      apply ae_restrict_of_ae
      rw [ae_iff]; simp
    filter_upwards [hI,ne] with u hu nu
    have op : u∈Ioo (0:ℝ) 1 := ⟨hu.1,lt_of_le_of_ne hu.2 nu⟩
    apply propext
    change (if u∈Ioo (0:ℝ) 1 then inverseCDF μ u else 0) ≤ x ↔ u≤cdf μ x
    rw [if_pos op]; exact inverse_le op x
  have sameμ := measure_congr same
  have marg : seedLaw (Iic (cdf μ x))=ENNReal.ofReal (cdf μ x) := by
    rw [seedLaw,Measure.restrict_apply measurableSet_Iic,Iic_inter_Ioc_of_le (cdf_le_one μ x),Real.volume_Ioc,sub_zero]
  have prob := ofReal_cdf (seedLaw.map f) x
  rw [Measure.map_apply mf measurableSet_Iic,sameμ,marg] at prob
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (cdf_nonneg _ _)).mp prob

/-- The private uniform draw used by every adaptive rule can sample any
standard Borel probability space, including a fresh sequence of independent
seeds for repeated attempts. -/
theorem private_uniform_simulates {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    ∃ f : ℝ → Ω, Measurable f ∧ seedLaw.map f=ν := by
  let g := embeddingReal Ω
  have mg := measurableEmbedding_embeddingReal Ω
  letI : IsProbabilityMeasure (ν.map g) := isProbabilityMeasure_map mg.measurable.aemeasurable
  obtain ⟨f,mf,h⟩ := private_uniform_simulates_real (ν.map g)
  obtain ⟨r,mr,inv⟩ := mg.exists_measurable_extend (g:=id) measurable_id (fun _ => inferInstance)
  exact ⟨r ∘ f,mr.comp mf,by rw [←Measure.map_map mr mf,h,Measure.map_map mr mg.measurable,inv,Measure.map_id]⟩

theorem private_uniform_simulates_iid : ∃ f : ℝ → ℕ → ℝ, Measurable f ∧
    seedLaw.map f=Measure.infinitePi (fun _ : ℕ => seedLaw) := private_uniform_simulates _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

