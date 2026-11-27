import MatrixGames.EquilibriumCertificates.AdaptiveGaussianPosterior
import MatrixGames.EquilibriumCertificates.StoppedGaussianEvidence

/-! # Normalized channel and product evidence under the reference experiment -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators
noncomputable section
variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evidence for one selected channel, with all other channel shifts fixed to zero. -/
def channelEvidenceAt (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι)
    (h : ℝ) (t : ℕ) (i : ι) (ω : Tape n m) : ℝ :=
  let xs := gaussianRecord P A ch t (atStage P ω t)
  spikeSlabEvidence h (recordCount xs i) (recordSum xs i)

private def oneShift (i : ι) (v : ℝ) (j : ι) : ℝ := if j=i then v else 0

private theorem oneShift_measurable (i : ι) : Measurable (oneShift i) := by
  apply measurable_pi_lambda _ fun j => ?_
  by_cases h : j=i <;> simp [oneShift,h,measurable_id,measurable_const] <;> exact measurable_id

private theorem one_record (xs : List (ι × ℝ)) (i : ι) (v : ℝ) :
    recordLikelihood (oneShift i v) xs =
      exp (v*recordSum xs i - (recordCount xs i:ℝ)*v^2/2) := by
  rw [recordLikelihood_factorizes, Finset.prod_eq_single i]
  · simp [oneShift]
  · intro j _ hj; simp [oneShift,hj]
  · simp

private def singleLR (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι)
    (i : ι) (t : ℕ) (w : ℝ × Tape n m) : ℝ≥0∞ :=
  ENNReal.ofReal (recordLikelihood (oneShift i w.1) (gaussianRecord P A ch t (atStage P w.2 t)))

private theorem singleLR_measurable (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (ch : Cell n m → ι) (i : ι) (t : ℕ) : Measurable (singleLR P A ch i t) :=
  ENNReal.measurable_ofReal.comp ((record_joint P A ch t).comp
    (((oneShift_measurable i).comp measurable_fst).prodMk ((measurable_atStage P t).comp measurable_snd)))

private theorem channel_as_mixture (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (ch : Cell n m → ι) {h : ℝ} (hh : 0<h) (i : ι) (t : ℕ) (ω : Tape n m) :
    ENNReal.ofReal (channelEvidenceAt P A ch h t i ω) =
      ∫⁻ v, singleLR P A ch i t (v,ω) ∂gaussianShiftPrior h := by
  let xs := gaussianRecord P A ch t (atStage P ω t)
  let k := recordCount xs i
  let z := recordSum xs i
  have eq := gaussianShiftPrior_evidence h hh k z (no_data_zero_sum xs i)
  have hi := Integrable.of_integral_ne_zero (eq.trans_ne (spikeSlab_pos h hh k z).ne')
  change ENNReal.ofReal (spikeSlabEvidence h k z) = _
  rw [← eq,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v => (Real.exp_pos _).le)]
  exact lintegral_congr (fun v => congrArg ENNReal.ofReal (one_record xs i v).symm)

theorem measurable_channelEvidenceAt (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (ch : Cell n m → ι) {h : ℝ} (hh : 0<h) (i : ι) (t : ℕ) :
    Measurable (channelEvidenceAt P A ch h t i) := by
  haveI := gaussianShiftPrior_probability h hh
  have mu := (singleLR_measurable P A ch i t).lintegral_prod_left' (μ:=gaussianShiftPrior h)
  have H : Measurable (fun ω => ENNReal.ofReal (channelEvidenceAt P A ch h t i ω)) := by
    simpa only [← channel_as_mixture P A ch hh] using mu
  have eq (ω : Tape n m) : (ENNReal.ofReal (channelEvidenceAt P A ch h t i ω)).toReal =
      channelEvidenceAt P A ch h t i ω := ENNReal.toReal_ofReal (spikeSlab_pos h hh _ _).le
  simpa only [Function.comp_def,eq] using ENNReal.measurable_toReal.comp H

/-- Each channel likelihood remains normalized under adaptive channel selection. -/
theorem channel_lintegral_one (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (ch : Cell n m → ι) {h : ℝ} (hh : 0<h) (i : ι) (t : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (channelEvidenceAt P A ch h t i ω) ∂law (gaussianCells A)) = 1 := by
  haveI := gaussianShiftPrior_probability h hh
  simp_rw [channel_as_mixture P A ch hh i t]
  have hm : Measurable (Function.uncurry (fun (ω : Tape n m) (v : ℝ) => singleLR P A ch i t (v,ω))) :=
    (singleLR_measurable P A ch i t).comp measurable_swap
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have one (v : ℝ) : (∫⁻ ω, singleLR P A ch i t (v,ω) ∂law (gaussianCells A)) = 1 := by
    have H := gaussian_stage_change P A ch (oneShift i v) t (fun _ => 1) measurable_const
    simpa only [singleLR,lintegral_const,measure_univ,mul_one,one_mul] using H.symm
  simp [one]

theorem product_lintegral_one (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (ch : Cell n m → ι) {h : ℝ} (hh : 0<h) (t : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (∏ i, channelEvidenceAt P A ch h t i ω) ∂law (gaussianCells A)) = 1 := by
  haveI := gaussianShiftPrior_probability h hh
  have H := spikeSlab_stage_change P A ch h hh t (fun _ => 1) measurable_const
  simpa only [channelEvidenceAt,gaussianRecordEvidence,lintegral_const,measure_univ,mul_one,one_mul]
    using H.symm

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
