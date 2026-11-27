import MatrixGames.EquilibriumCertificates.GaussianShiftPrior
import MatrixGames.EquilibriumCertificates.TranscriptLikelihood

/-! # Gaussian likelihoods in the matrix-query tape experiment -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal
noncomputable section

private theorem gaussian_unit_mean (z : ℝ) : (∫ x : ℝ, x ∂gaussianReal z 1) = z := by
  have M : mgf id (gaussianReal z 1) = fun t => Real.exp (z*t+t^2/2) := by
    funext t
    simpa using mgf_gaussianReal (X:=id) (p:=gaussianReal z 1) (μ:=z) (v:=1) (by simp) t
  have I : integrableExpSet id (gaussianReal z 1) = univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply mgf_pos_iff.mp
    rw [M]
    positivity
  have D := deriv_mgf_zero (X:=id) (μ:=gaussianReal z 1) (by simp [I])
  have d := ((((hasDerivAt_id (0:ℝ)).const_mul z).add ((hasDerivAt_pow 2 0).div_const 2)).exp).deriv
  simp only [id_eq] at d
  rw [M,d] at D
  simpa using D.symm

/-- Genuine unit-variance Gaussian cell laws at every real matrix. -/
def gaussianCells {n m : ℕ} (A : Fin n → Fin m → ℝ) : CellLaws A 1 where
  marginal a := gaussianReal (A a.1 a.2) 1
  probability _ := inferInstance
  mean a := gaussian_unit_mean _
  proxy a := by
    let μ := A a.1 a.2
    have hm : (gaussianReal μ 1).map (fun x => x - μ) = gaussianReal 0 1 := by
      simpa [sub_eq_add_neg] using gaussianReal_map_add_const (μ:=μ) (v:=1) (-μ)
    have M (t : ℝ) := mgf_gaussianReal hm t
    constructor
    · intro t
      exact Integrable.of_integral_ne_zero ((M t).trans_ne (Real.exp_ne_zero _))
    · intro t
      simpa using (M t).le

/-- One-step change of Gaussian mean, using the centered observed increment. -/
theorem shiftedGaussian_withDensity (a b : ℝ) :
    gaussianReal (a+b) 1 = (gaussianReal a 1).withDensity
      (fun y => ENNReal.ofReal (Real.exp (b*(y-a)-b^2/2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF a 1) (by fun_prop)]
  congr 1
  funext y
  change ENNReal.ofReal (gaussianPDFReal (a+b) 1 y) =
    ENNReal.ofReal (gaussianPDFReal a 1 y) * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All selected centered observations and their channels, in reverse chronological order. -/
def gaussianRecord (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι) :
    ℕ → Past → List (ι × ℝ)
  | 0, _ => []
  | t+1, h =>
    let old := pastPrefix t h
    let a := P.cell t old
    (channel a,h.2 t-A a.1 a.2) :: gaussianRecord P A channel t old

def shiftedBoard (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι) (θ : ι → ℝ) :=
  fun i j => A i j + θ (channel (i,j))

private def shiftedRatio (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι) (θ : ι → ℝ)
    (a : Cell n m) (y : ℝ) :=
  ENNReal.ofReal (Real.exp (θ (channel a)*(y-A a.1 a.2)-(θ (channel a))^2/2))

omit [Fintype ι] [DecidableEq ι] in
private theorem transcriptRatio_eq_record (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (θ : ι → ℝ) (t : ℕ) (h : Past) :
    transcriptDensity P (shiftedRatio A channel θ) t h =
      ENNReal.ofReal (recordLikelihood θ (gaussianRecord P A channel t h)) := by
  induction t generalizing h with
  | zero => simp [transcriptDensity,gaussianRecord,recordLikelihood]
  | succ t ih =>
    simp only [transcriptDensity,gaussianRecord,recordLikelihood,shiftedRatio,ih,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
/-- Fixed-shift likelihood on the actual matrix observation tapes. -/
theorem gaussian_stage_change (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (θ : ι → ℝ) (t : ℕ) (f : Past → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (atStage P ω t) ∂law (gaussianCells (shiftedBoard A channel θ))) =
      ∫⁻ ω, ENNReal.ofReal (recordLikelihood θ (gaussianRecord P A channel t (atStage P ω t))) *
        f (atStage P ω t) ∂law (gaussianCells A) := by
  refine (transcript_change_of_measure P (gaussianCells A) (gaussianCells (shiftedBoard A channel θ))
    (shiftedRatio A channel θ) (fun a => by unfold shiftedRatio; fun_prop)
    (fun a => shiftedGaussian_withDensity _ _) t f hf).trans ?_
  simp only [transcriptRatio_eq_record]

omit [Fintype ι] [DecidableEq ι] in
/-- Fixed-shift likelihood identity restricted to a first-stop stratum. -/
theorem gaussian_firstStop_change (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (θ : ι → ℝ) (t : ℕ) (g : Past → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω in {ω | firstStop P t ω}, g (atStage P ω t)
      ∂law (gaussianCells (shiftedBoard A channel θ))) =
      ∫⁻ ω in {ω | firstStop P t ω}, ENNReal.ofReal
        (recordLikelihood θ (gaussianRecord P A channel t (atStage P ω t))) *
        g (atStage P ω t) ∂law (gaussianCells A) := by
  rw [firstStop_change_of_measure P (gaussianCells A) (gaussianCells (shiftedBoard A channel θ))
    (shiftedRatio A channel θ) (fun a => by unfold shiftedRatio; fun_prop)
    (fun a => shiftedGaussian_withDensity _ _) t g hg]
  simp only [transcriptRatio_eq_record]

private theorem prefix_meas (t : ℕ) : Measurable (pastPrefix t) := by
  apply measurable_fst.prodMk
  refine measurable_pi_lambda _ fun j => ?_
  by_cases hj : j<t
  · simpa [pastPrefix,hj] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : Past → _))
  · simp [pastPrefix,hj,measurable_const]

omit [Fintype ι] [DecidableEq ι] in
theorem record_joint (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (t : ℕ) :
    Measurable (fun w : (ι → ℝ) × Past => recordLikelihood w.1 (gaussianRecord P A channel t w.2)) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let a : (ι → ℝ) × Past → Cell n m := fun w => P.cell t (pastPrefix t w.2)
    have am : Measurable a := (P.cell_m t).comp ((prefix_meas t).comp measurable_snd)
    have sm : Measurable (fun w : (ι → ℝ) × Past => w.1 (channel (a w))) :=
      (measurable_from_prod_countable (f:= fun p : (ι → ℝ) × Cell n m => p.1 (channel p.2))
        (fun j => measurable_pi_apply (channel j))).comp (measurable_fst.prodMk am)
    have xm : Measurable (fun w : (ι → ℝ) × Past => w.2.2 t - A (a w).1 (a w).2) :=
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)).sub
        ((measurable_of_countable (f:= fun p : Cell n m => A p.1 p.2)).comp am)
    have rm := ih.comp (measurable_fst.prodMk ((prefix_meas t).comp measurable_snd))
    exact (((sm.mul xm).sub ((sm.pow_const 2).div_const 2)).exp).mul rm

private theorem integrated_weight (h : ℝ) (hh : 0<h) (xs : List (ι × ℝ)) :
    (∫⁻ θ, ENNReal.ofReal (recordLikelihood θ xs)
       ∂Measure.pi (fun _ : ι => gaussianShiftPrior h)) =
      ENNReal.ofReal (∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i)) := by
  have H := spikeSlab_recordLikelihood h hh xs
  have hi := Integrable.of_integral_ne_zero (H.trans_ne
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (spikeSlab_pos _ hh _ _).ne')))
  have pos (θ : ι → ℝ) : 0 ≤ recordLikelihood θ xs := by
    rw [recordLikelihood_factorizes]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ pos),H]

/-- Product evidence evaluated from the centered action/observation record. -/
def gaussianRecordEvidence (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (h : ℝ) (t : ℕ) (x : Past) : ℝ≥0∞ :=
  let xs := gaussianRecord P A channel t x
  ENNReal.ofReal (∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i))

private theorem integrated_tape_weight (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (h : ℝ) (hh : 0<h) (t : ℕ) (g : Past → ℝ≥0∞) (hg : Measurable g)
    (μ : Measure (Tape n m)) [SFinite μ] :
    (∫⁻ θ, ∫⁻ ω, ENNReal.ofReal
        (recordLikelihood θ (gaussianRecord P A channel t (atStage P ω t))) * g (atStage P ω t)
        ∂μ ∂Measure.pi (fun _ : ι => gaussianShiftPrior h)) =
      ∫⁻ ω, gaussianRecordEvidence P A channel h t (atStage P ω t) * g (atStage P ω t) ∂μ := by
  haveI := gaussianShiftPrior_probability h hh
  have joint := (record_joint P A channel t).comp
    (measurable_fst.prodMk ((measurable_atStage P t).comp measurable_snd))
  have hm : Measurable (fun p : (ι → ℝ) × Tape n m => ENNReal.ofReal
      (recordLikelihood p.1 (gaussianRecord P A channel t (atStage P p.2 t))) * g (atStage P p.2 t)) :=
    (ENNReal.measurable_ofReal.comp joint).mul (hg.comp ((measurable_atStage P t).comp measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro ω
  have wi := (record_joint P A channel t).comp (measurable_id.prodMk
    (measurable_const (a:=atStage P ω t)))
  have wi' : Measurable (fun θ => ENNReal.ofReal
    (recordLikelihood θ (gaussianRecord P A channel t (atStage P ω t)))) :=
    ENNReal.measurable_ofReal.comp wi
  rw [lintegral_mul_const _ wi', integrated_weight h hh]
  rfl

/-- Actual tape law, mixed alternatives, and its likelihood on each first-stop stratum. -/
theorem spikeSlab_firstStop_change (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (h : ℝ) (hh : 0<h) (t : ℕ) (g : Past → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ, ∫⁻ ω in {ω | firstStop P t ω}, g (atStage P ω t)
        ∂law (gaussianCells (shiftedBoard A channel θ))
        ∂Measure.pi (fun _ : ι => gaussianShiftPrior h)) =
      ∫⁻ ω in {ω | firstStop P t ω},
        gaussianRecordEvidence P A channel h t (atStage P ω t) * g (atStage P ω t)
        ∂law (gaussianCells A) := by
  refine Eq.trans (lintegral_congr (fun θ => ?_)) (integrated_tape_weight P A channel h hh t g hg _)
  rw [firstStop_change_of_measure P (gaussianCells A) (gaussianCells (shiftedBoard A channel θ))
    (shiftedRatio A channel θ) (fun a => by unfold shiftedRatio; fun_prop)
    (fun a => shiftedGaussian_withDensity _ _) t g hg]
  simp only [transcriptRatio_eq_record]

/-- Unstopped fixed-horizon counterpart for all nonnegative measurable tests. -/
theorem spikeSlab_stage_change (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (h : ℝ) (hh : 0<h) (t : ℕ) (g : Past → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ, ∫⁻ ω, g (atStage P ω t) ∂law (gaussianCells (shiftedBoard A channel θ))
        ∂Measure.pi (fun _ : ι => gaussianShiftPrior h)) =
      ∫⁻ ω, gaussianRecordEvidence P A channel h t (atStage P ω t) * g (atStage P ω t)
        ∂law (gaussianCells A) := by
  exact Eq.trans (lintegral_congr (fun θ => gaussian_stage_change P A channel θ t g hg))
    (integrated_tape_weight P A channel h hh t g hg _)
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
