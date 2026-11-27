import MatrixGames.EquilibriumCertificates.EvidenceMeans

/-! # Reverse entropy on the realized Gaussian observation record -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators
noncomputable section
variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuing the query map beyond any provisional stop preserves its histories. -/
def continueQueries (P : Rule n m) : Rule n m :=
  { P with halt := fun _ _ => false, halt_m := fun _ => measurable_const }

private theorem continued_stage (P : Rule n m) (ω : Tape n m) (t : ℕ) :
    atStage (continueQueries P) ω t = atStage P ω t := by
  unfold atStage
  congr 1
  induction t with
  | zero => rfl
  | succ t ih => simp only [history,ih] <;> rfl

private theorem continued_record (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι)
    (t : ℕ) (x : Past) : gaussianRecord (continueQueries P) A ch t x = gaussianRecord P A ch t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [gaussianRecord,ih] <;> rfl

theorem evidence_half {h : ℝ} (hh : 0<h) (n : ℕ) (z : ℝ) : 1/2 ≤ spikeSlabEvidence h n z := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · norm_num [spikeSlabEvidence]
  · have nn : 0 ≤ ∫ u in (0)..h, precisionEvidence n z u :=
      intervalIntegral.integral_nonneg hh.le (fun _ _ => by unfold precisionEvidence; positivity)
    simp only [spikeSlabEvidence, if_neg hn.ne']
    linarith [div_nonneg nn hh.le]

/-- The positive, affine-normalized negative log likelihood. -/
def likelihoodLoss (x : ℝ) := x-1-log x

theorem likelihoodLoss_nonneg {x : ℝ} (hx : 0<x) : 0 ≤ likelihoodLoss x := by
  unfold likelihoodLoss
  linarith [log_le_sub_one_of_pos hx]

theorem integrals_of_evidence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hm : Measurable f) (lb : ℝ) (hl : 0<lb)
    (lower : ∀ ω, lb ≤ f ω) (mass : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) = 1) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = 1 ∧ Integrable (fun ω => log (f ω)) μ := by
  have pos := fun ω => hl.trans_le (lower ω)
  have ae := ae_of_all μ (fun ω => (pos ω).le)
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable ae).mp
    (mass.trans_ne ENNReal.one_ne_top)
  have he := (ofReal_integral_eq_lintegral_ofReal hi ae).trans mass
  have hm' : (∫ ω, f ω ∂μ) = 1 := by
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun ω => (pos ω).le)),ENNReal.toReal_one]
      using congrArg ENNReal.toReal he
  refine ⟨hi,hm',integrable_of_le_of_le (Real.measurable_log.comp hm).aestronglyMeasurable
    (g₁ := fun _ => log lb) (g₂ := f) ?_ ?_ (integrable_const _) hi⟩
  · exact ae_of_all _ fun ω => Real.log_le_log hl (lower ω)
  · exact ae_of_all _ fun ω => (log_le_sub_one_of_pos (pos ω)).trans (by linarith)

theorem fixed_record_entropy (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (ch : Cell n m → ι) {h : ℝ} (hh : 0 < h) (t : ℕ) :
    let M := channelEvidenceAt P A ch h t
    let μ := law (gaussianCells A)
    (∫ ω, likelihoodLoss (∏ i, M i ω) ∂μ) =
       ∑ i, ∫ ω, likelihoodLoss (M i ω) ∂μ ∧
    (∫ ω, likelihoodLoss (∏ i, M i ω) ∂μ) ≤ 7*(t:ℝ)/(2*h) := by
  classical
  let M := channelEvidenceAt P A ch h t
  let tot (ω : Tape n m) := ∏ i, M i ω
  let μ := law (gaussianCells A)
  have p (i : ι) (ω) : 0 < M i ω := spikeSlab_pos h hh _ _
  have meas i := measurable_channelEvidenceAt P A ch hh i t
  have each i := integrals_of_evidence (μ:=μ) (M i) (meas i) (1/2) (by norm_num)
    (fun _ => evidence_half hh _ _) (channel_lintegral_one P A ch hh i t)
  have tm : Measurable tot := Finset.measurable_prod _ (fun i _ => meas i)
  have tf (ω : Tape n m) : (1/2:ℝ)^(Fintype.card ι) ≤ tot ω := by
    simpa only [Finset.prod_const,Finset.card_univ] using Finset.prod_le_prod
      (s:=Finset.univ) (f:=fun _ : ι => (1/2:ℝ)) (g:=fun i => M i ω)
      (fun _ _ => by norm_num) (fun i _ => evidence_half hh _ _)
  have allM := integrals_of_evidence (μ:=μ) tot tm _ (by positivity) tf
    (product_lintegral_one P A ch hh t)
  have ltM (ω) : log (tot ω) = ∑ i, log (M i ω) := Real.log_prod _ _ (fun i _ => (p i ω).ne')
  have logsum : (∫ ω, log (tot ω) ∂μ) = ∑ i, ∫ ω, log (M i ω) ∂μ := by
    simp_rw [ltM]
    exact integral_finset_sum _ (fun i _ => (each i).2.2)
  have lossint (f : Tape n m → ℝ) (hf : Integrable f μ) (E : (∫ ω,f ω ∂μ)=1)
      (hl : Integrable (fun ω => log (f ω)) μ) :
      (∫ ω, likelihoodLoss (f ω) ∂μ) = -(∫ ω, log (f ω) ∂μ) := by
    unfold likelihoodLoss
    have mf : Integrable (fun ω => f ω - 1) μ := hf.sub (integrable_const (1:ℝ))
    rw [integral_sub mf hl,integral_sub hf (integrable_const (1:ℝ)),E]
    simp
  change (∫ ω, likelihoodLoss (tot ω) ∂μ) = (∑ i, ∫ ω, likelihoodLoss (M i ω) ∂μ) ∧
    (∫ ω, likelihoodLoss (tot ω) ∂μ) ≤ 7*(t:ℝ)/(2*h)
  rw [lossint tot allM.1 allM.2.1 allM.2.2]
  constructor
  · simp_rw [fun i => lossint (M i) (each i).1 (each i).2.1 (each i).2.2]
    rw [logsum,Finset.sum_neg_distrib]
  · let Q := continueQueries P
    have live (ω : Tape n m) {s : ℕ} : ¬stops Q s ω := by simp [stops,Q,continueQueries]
    have equip (i : ι) (ω : Tape n m) := stoppedStats_match_record Q A ch i t ω (fun _ => live ω)
    have matchM (ω) : stoppedRecordEvidence Q A ch h t (atStage Q ω t) = tot ω := by
      unfold stoppedRecordEvidence tot
      apply Finset.prod_congr rfl
      intro i _
      simp only [equip i ω]
      change spikeSlabEvidence _ (recordCount (gaussianRecord (continueQueries P) _ _ _ _) _)
        (recordSum (gaussianRecord (continueQueries P) _ _ _ _) _) = _
      simp only [Q,continued_record,continued_stage]
      rfl
    have Nt (ω) : stoppedSampleCount Q A ch t (atStage Q ω t) = t := by
      rw [stoppedSampleCount_eq]
      have l (j : ℕ) : readsAt Q j (atStage Q ω j) := (readsAt_stage_iff _ _ _).mpr (fun _ => live ω)
      simp [l]
    let k := (Fintype.card ι : ℝ)
    have H := taped_stopped_logEvidence Q A ch h hh t
    simp only [matchM,Nt] at H
    have non (ω) : 0 ≤ 4*h*log (tot ω)+14*(t:ℝ)+k*h := by
      have charge (i : ι) : 0 ≤ 4*h*log (M i ω) + 14*((recordCount (gaussianRecord P A ch t
          (atStage P ω t)) i):ℝ) + h := (stoppedEvidenceCharge_nonneg h hh.le _ _).trans
            (charge_le_spikeSlab h hh _ _)
      have sum := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => charge i)
      have ct : (∑ i, recordCount (gaussianRecord P A ch t (atStage P ω t)) i) = t := by
        have cnt := Nt ω
        unfold stoppedSampleCount at cnt
        simp only [fun i => equip i ω] at cnt
        simpa only [Q,continued_record,continued_stage] using cnt
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ← Nat.cast_sum,ct,← ltM] at sum
      exact sum
    have integr := ((allM.2.2.const_mul (4*h)).add
      (integrable_const (μ:=μ) (14*(t:ℝ)))).add (integrable_const (k*h))
    have X := ofReal_integral_eq_lintegral_ofReal integr (ae_of_all μ non)
    simp only [Pi.add_apply] at X
    change ENNReal.ofReal (k*h) ≤ _ at H
    rw [←X] at H
    have positive : 0 ≤ ∫ ω, 4*h*log (tot ω)+14*(t:ℝ)+k*h ∂μ := integral_nonneg non
    have R := (ENNReal.ofReal_le_ofReal_iff positive).mp H
    rw [integral_add _ (integrable_const _),integral_add _ (integrable_const _),integral_const_mul] at R
    · simp only [integral_const,measureReal_univ_eq_one,one_smul] at R
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    · exact allM.2.2.const_mul _
    · exact (allM.2.2.const_mul _).add (integrable_const _)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
