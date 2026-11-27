import MatrixGames.EquilibriumCertificates.AdaptiveGaussianLikelihood
import MatrixGames.EquilibriumCertificates.PosteriorIntervals

/-! # The posterior on independent Gaussian mean shifts after adaptive sampling -/
namespace MatrixGames.EquilibriumCertificates
open MeasureTheory Real Set
open scoped ENNReal BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of the row posterior laws on a realized record. -/
def recordPosterior (h : ℝ) (xs : List (ι × ℝ)) : Measure (ι → ℝ) :=
  Measure.pi fun i => rowPosterior h (recordCount xs i) (recordSum xs i)

/-- The normalized joint likelihood gives exactly the product of the posterior
laws of the individual channels, even for an interleaved observation record. -/
theorem recordPosterior_eq (h : ℝ) (hh : 0<h) (xs : List (ι × ℝ)) :
    recordPosterior h xs = (Measure.pi fun _ : ι => gaussianShiftPrior h).withDensity
      (fun θ => ENNReal.ofReal (recordLikelihood θ xs /
        ∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i))) := by
  let k := recordCount xs
  let z := recordSum xs
  let M := fun i => spikeSlabEvidence h (k i) (z i)
  let f := fun i (a : ℝ) => Real.exp (a*z i-(k i:ℝ)*a^2/2) / M i
  haveI := gaussianShiftPrior_probability h hh
  haveI (i : ι) : IsProbabilityMeasure (rowPosterior h (k i) (z i)) :=
    rowPosterior_probability hh _ _ (no_data_zero_sum xs i)
  have fi (i : ι) : Integrable (f i) (gaussianShiftPrior h) :=
    (Integrable.of_integral_ne_zero ((gaussianShiftPrior_evidence h hh _ _ (no_data_zero_sum xs i)).trans_ne
      (spikeSlab_pos h hh _ _).ne')).div_const _
  have fp (i : ι) (a : ℝ) : 0 ≤ f i a := div_nonneg (Real.exp_pos _).le (spikeSlab_pos h hh _ _).le
  change Measure.pi (fun i => rowPosterior h (k i) (z i)) = _
  apply Measure.pi_eq
  intro s hs
  let μ := fun i => (gaussianShiftPrior h).restrict (s i)
  have sig (i : ι) : SigmaFinite (μ i) := inferInstanceAs (SigmaFinite ((gaussianShiftPrior h).restrict (s i)))
  let spaces := fun i => (⟨μ i⟩ : MeasureSpace ℝ)
  have prodint : Integrable (fun θ : ι → ℝ => ∏ i, f i (θ i)) (Measure.pi μ) :=
    @Integrable.fintype_prod_dep ℝ _ ι _ (fun _ => ℝ) f spaces sig (fun i => (fi i).restrict)
  have product : (∫ θ : ι → ℝ, ∏ i, f i (θ i) ∂Measure.pi μ) = ∏ i, ∫ a, f i a ∂μ i :=
    @integral_fintype_prod_eq_prod ℝ _ ι _ (fun _ => ℝ) f spaces sig
  have density (θ : ι → ℝ) : recordLikelihood θ xs / (∏ i, M i) = ∏ i, f i (θ i) := by
    rw [recordLikelihood_factorizes,Finset.prod_div_distrib]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  change (∫⁻ θ : ι → ℝ, ENNReal.ofReal (recordLikelihood θ xs / (∏ i, M i)) ∂Measure.pi μ) = _
  simp_rw [density]
  rw [← ofReal_integral_eq_lintegral_ofReal prodint (ae_of_all _ (fun θ => Finset.prod_nonneg
    (fun i _ => fp i (θ i)))),product,ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg (fun a => fp i a))]
  apply Finset.prod_congr rfl
  intro i _
  rw [rowPosterior,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (fi i).restrict (ae_of_all _ (fp i))

/-- Bayes' formula against every measurable test of the unknown shifts. -/
theorem recordPosterior_test (h : ℝ) (hh : 0<h) (xs : List (ι × ℝ))
    (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ, ENNReal.ofReal (recordLikelihood θ xs) * g θ
      ∂Measure.pi fun _ : ι => gaussianShiftPrior h) =
      ENNReal.ofReal (∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i)) *
        ∫⁻ θ, g θ ∂recordPosterior h xs := by
  let M := ∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i)
  have mp : 0 < M := Finset.prod_pos (fun i _ => spikeSlab_pos h hh _ _)
  have meas : Measurable (fun θ => ENNReal.ofReal (recordLikelihood θ xs / M)) := by
    simp_rw [recordLikelihood_factorizes]
    fun_prop
  rw [recordPosterior_eq h hh,lintegral_withDensity_eq_lintegral_mul _ meas hg]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (meas.mul hg)]
  refine lintegral_congr (fun θ => ?_)
  change _ = ENNReal.ofReal M * (ENNReal.ofReal (recordLikelihood θ xs/M) * g θ)
  rw [← mul_assoc, ← ENNReal.ofReal_mul mp.le, show M * (recordLikelihood θ xs/M) =
    recordLikelihood θ xs by field_simp]

end
end MatrixGames.EquilibriumCertificates

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

private theorem integrate_posterior_test (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (h : ℝ) (hh : 0<h) (t : ℕ)
    (g : (ι → ℝ) × Past → ℝ≥0∞) (hg : Measurable g) (μ : Measure (Tape n m)) [SFinite μ] :
    (∫⁻ θ, ∫⁻ ω, ENNReal.ofReal (recordLikelihood θ (gaussianRecord P A channel t (atStage P ω t))) *
        g (θ,atStage P ω t) ∂μ ∂Measure.pi fun _ : ι => gaussianShiftPrior h) =
      ∫⁻ ω, gaussianRecordEvidence P A channel h t (atStage P ω t) *
        (∫⁻ θ, g (θ,atStage P ω t) ∂recordPosterior h (gaussianRecord P A channel t (atStage P ω t)))
        ∂μ := by
  haveI := gaussianShiftPrior_probability h hh
  have pair : Measurable (fun p : (ι → ℝ) × Tape n m => (p.1,atStage P p.2 t)) :=
    measurable_fst.prodMk ((measurable_atStage P t).comp measurable_snd)
  have joint : Measurable (fun p : (ι → ℝ) × Tape n m => ENNReal.ofReal
      (recordLikelihood p.1 (gaussianRecord P A channel t (atStage P p.2 t))) * g (p.1,atStage P p.2 t)) :=
    (ENNReal.measurable_ofReal.comp ((record_joint P A channel t).comp pair)).mul (hg.comp pair)
  rw [lintegral_lintegral_swap joint.aemeasurable]
  apply lintegral_congr
  intro ω
  exact recordPosterior_test h hh _ _ (hg.comp (measurable_id.prodMk measurable_const))

/-- Under the joint experiment that draws unknown mean shifts and runs the
adaptive rule, every nonnegative measurable function of the hidden means and
stage history integrates under the explicit product posterior, weighted by the
history's marginal evidence. -/
theorem spikeSlab_stage_posterior (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (h : ℝ) (hh : 0<h) (t : ℕ)
    (g : (ι → ℝ) × Past → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ, ∫⁻ ω, g (θ,atStage P ω t) ∂law (gaussianCells (shiftedBoard A channel θ))
        ∂Measure.pi fun _ : ι => gaussianShiftPrior h) =
      ∫⁻ ω, gaussianRecordEvidence P A channel h t (atStage P ω t) *
        (∫⁻ θ, g (θ,atStage P ω t) ∂recordPosterior h (gaussianRecord P A channel t (atStage P ω t)))
        ∂law (gaussianCells A) := by
  exact Eq.trans (lintegral_congr (fun θ => gaussian_stage_change P A channel θ t _
    (hg.comp (measurable_const.prodMk measurable_id)))) (integrate_posterior_test P A channel h hh t g hg _)

/-- Product posterior identity on the original randomized tape at first stopping,
allowing arbitrary joint tests of the latent shifts and the actual stopped output. -/
theorem spikeSlab_firstStop_posterior (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (h : ℝ) (hh : 0<h) (t : ℕ)
    (g : (ι → ℝ) × Past → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ, ∫⁻ ω in {ω | firstStop P t ω}, g (θ,atStage P ω t) ∂law (gaussianCells (shiftedBoard A channel θ))
        ∂Measure.pi fun _ : ι => gaussianShiftPrior h) =
      ∫⁻ ω in {ω | firstStop P t ω}, gaussianRecordEvidence P A channel h t (atStage P ω t) *
        (∫⁻ θ, g (θ,atStage P ω t) ∂recordPosterior h (gaussianRecord P A channel t (atStage P ω t)))
        ∂law (gaussianCells A) := by
  exact Eq.trans (lintegral_congr (fun θ => gaussian_firstStop_change P A channel θ t _
    (hg.comp (measurable_const.prodMk measurable_id)))) (integrate_posterior_test P A channel h hh t g hg _)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
