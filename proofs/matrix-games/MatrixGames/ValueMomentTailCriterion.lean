import MatrixGames.FiniteGameEndpointMoments
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open MeasureTheory Set
open scoped ENNReal
namespace GameUniqueness

private theorem column_bad_union (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (n : ℕ) : 1 - (μ (Iic t))^n ≤ n * μ (Ioi t) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let D := univ.pi (fun _ : Fin n => Iic t)
  have hm : ν D = (μ (Iic t))^n := by
    change (Measure.pi _) (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp
  rw [← hm, ← measure_univ (μ := ν), ← measure_compl
    (MeasurableSet.univ_pi (fun _ : Fin n => measurableSet_Iic)) (measure_ne_top ν D)]
  have hu : Dᶜ = ⋃ i : Fin n, (fun z : Fin n → ℝ => z i) ⁻¹' Ioi t := by
    ext z
    change (¬ ∀ i ∈ (univ : Set (Fin n)), z i ∈ Iic t) ↔ _
    simp only [mem_univ, true_implies, mem_Iic, mem_iUnion, mem_preimage, mem_Ioi, not_forall, not_le]
  rw [hu]
  apply (measure_iUnion_fintype_le ν _).trans
  have he (i : Fin n) : ν ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi t) = μ (Ioi t) := by
    have h := column_marginal μ i
    exact h.measure_preimage measurableSet_Ioi.nullMeasurableSet
  simp [he]

/-- Finite-size power sandwich for the positive tail of the actual saddle value. -/
theorem iid_value_tail_power (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    μ (Ioi t)^n ≤ iidColumns μ n ((boardValue hn) ⁻¹' Ioi t) ∧
    iidColumns μ n ((boardValue hn) ⁻¹' Ioi t) ≤ (n : ℝ≥0∞)^n * μ (Ioi t)^n := by
  obtain ⟨l,u⟩ := iid_boardValue_tail μ hn t
  refine ⟨l,u.trans ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left' (column_bad_union μ t n) _

/-- An exact tail criterion at every fixed dimension and positive real order.
The change of variable u=t^s puts the weight s*t^(s-1) into du. -/
theorem positive_moment_iff_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : 0 < s) :
    Integrable (fun b => (max (boardValue hn b) 0)^s) (iidColumns μ n) ↔
      (∫⁻ u : ℝ in Ioi 0, μ (Ioi (u ^ s⁻¹)) ^ n) ≠ ∞ := by
  let f := fun b => (max (boardValue hn b) 0)^s
  let ν := iidColumns μ n
  have hfm : Measurable f := (Real.continuous_rpow_const hs.le).measurable.comp
    ((measurable_boardValue hn).max measurable_const)
  have hfn : 0 ≤ᵐ[ν] f := Filter.Eventually.of_forall fun _ =>
    Real.rpow_nonneg (le_max_right _ _) _
  change Integrable f ν ↔ _
  rw [← lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable hfn,
    lintegral_eq_lintegral_meas_lt ν hfn hfm.aemeasurable]
  have level (u : ℝ) (hu : 0 < u) :
      {b | u < f b} = (boardValue hn) ⁻¹' Ioi (u^s⁻¹) := by
    ext b
    change u < (max (boardValue hn b) 0)^s ↔ u^s⁻¹ < boardValue hn b
    have hpow : (u ^ s⁻¹)^s = u := by
      rw [← Real.rpow_mul hu.le,inv_mul_cancel₀ hs.ne',Real.rpow_one]
    conv_lhs => rw [← hpow]
    rw [Real.rpow_lt_rpow_iff (Real.rpow_nonneg hu.le _) (le_max_right _ _) hs]
    simp [lt_max_iff,not_lt_of_ge (Real.rpow_nonneg hu.le s⁻¹)]
  have hlo : (∫⁻ u : ℝ in Ioi 0, μ (Ioi (u^s⁻¹))^n) ≤
      ∫⁻ u : ℝ in Ioi 0, ν {b | u < f b} := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [level u hu]; exact (iid_value_tail_power μ hn _).1
  have hhi : (∫⁻ u : ℝ in Ioi 0, ν {b | u < f b}) ≤
      (n : ℝ≥0∞)^n * ∫⁻ u : ℝ in Ioi 0, μ (Ioi (u^s⁻¹))^n := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [level u hu]; exact (iid_value_tail_power μ hn _).2
  exact ⟨fun h => ne_top_of_le_ne_top h hlo, fun h =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) h) hhi⟩

end GameUniqueness
