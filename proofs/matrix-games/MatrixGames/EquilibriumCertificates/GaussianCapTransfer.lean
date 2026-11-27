import MatrixGames.EquilibriumCertificates.GaussianCapGeometry

/-! # From posterior security at the cap to rare inexpensive boards

The diffuse-strategy event concerns the realized board and is allowed to
depend on it arbitrarily. It costs its original prior probability once.
Uniform control of the remaining posterior success probability pays once
because the predictive evidence integrates to one. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set Real
open MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

private theorem test_indicator {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]
    (μ : Measure O) (f : O→D) (mf : Measurable f) (U : Set D) (mu : MeasurableSet U) :
    (∫⁻ y, U.indicator (fun _ => (1:ℝ≥0∞)) (f y) ∂μ)=μ (f ⁻¹' U) := by
  classical
  have eq : (fun y => U.indicator (fun _ => (1:ℝ≥0∞)) (f y))=(f ⁻¹' U).indicator 1 := by
    funext y; by_cases h : f y∈U <;> simp [Set.indicator,h]
  rw [eq]; exact lintegral_indicator_one (mu.preimage mf)

/-- Integrated probability of any measurable event depending on both the true
board and the physical observed record. -/
theorem gaussian_capped_event_law (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι)
    (η : ℝ) (v : ℝ≥0) (hv : v≠0) (t : ℕ) (S : Set ((ι→ℝ)×Past)) (ms : MeasurableSet S) :
    let Q := scaledRule η P
    (∫⁻ θ,law (scaledCells η (gaussianCells (shiftedBoard A ch θ))) {ω | (θ,atStage P ω t)∈S}
      ∂Measure.pi fun _ : ι => gaussianReal 0 v) =
      ∫⁻ ω, let xs := gaussianRecord Q A ch t (atStage Q ω t)
        ENNReal.ofReal (normalRecordEvidence v xs) *
          (normalRecordPosterior v xs) {θ | (θ,scalePast η (atStage Q ω t))∈S} ∂law (gaussianCells A) := by
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have eq := scaled_gaussian_board_stage_posterior P A ch η v hv t g (measurable_const.indicator ms)
  refine Eq.trans (lintegral_congr fun θ => ?_) (eq.trans (lintegral_congr fun ω => ?_))
  · exact (test_indicator _ _ (measurable_const.prodMk (measurable_atStage P t)) _ ms).symm
  · exact congrArg (_*·) (test_indicator _ _ (measurable_id.prodMk measurable_const) _ ms)

theorem gaussian_evidence_mean_one (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι)
    (v : ℝ≥0) (hv : v≠0) (t : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (normalRecordEvidence v (gaussianRecord P A ch t (atStage P ω t)))
      ∂law (gaussianCells A))=1 := by
  have piProb (xs : List (ι×ℝ)) : IsProbabilityMeasure (normalRecordPosterior v xs) := by
    unfold normalRecordPosterior channelPosterior; infer_instance
  haveI (xs : List (ι×ℝ)) := piProb xs
  have eq := gaussian_board_stage_posterior P A ch v hv t (fun _ => 1) measurable_const
  simpa using eq.symm

/-- The cost can be small on at most four times the sum of the diffuse-board
failure probability and the supremum of the remaining posterior security
probabilities on the capped records. -/
theorem gaussian_cap_posterior_cost [Nonempty (Fin n)] [Nonempty (Fin m)] (P : Rule n m)
    (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (η ε δ : ℝ) (v : ℝ≥0) (hv : v≠0)
    (small : δ≤1/10) (ok : globallyCorrect P (BlockContrast.sqNN η*1) ε δ)
    (f : Answer n m) (t : ℕ) (D : Set (ι→ℝ)) (md : MeasurableSet D) (b : ℝ≥0∞)
    (post : ∀ x : Past, let xs := gaussianRecord (scaledRule η P) A ch t x
      normalRecordPosterior v xs {θ | θ∉D ∧
        secureReport P f t (scaleBoard η (shiftedBoard A ch θ)) ε (scalePast η x)} ≤ b) :
    let ν := Measure.pi fun _ : ι => gaussianReal 0 v
    ENNReal.ofReal (1/4:ℝ)*ν {θ | expected P (scaledCells η (gaussianCells (shiftedBoard A ch θ)))<
      ENNReal.ofReal ((t:ℝ)/2)} ≤ ν D + b := by
  classical
  let ν := Measure.pi fun _ : ι => gaussianReal 0 v
  let Q := scaledRule η P
  let S := {p : (ι→ℝ)×Past | p.1∉D ∧ secureReport P f t (scaleBoard η (shiftedBoard A ch p.1)) ε p.2}
  have ms : MeasurableSet S := (md.compl.preimage measurable_fst).inter <|
    joint_secure_measurable P f t ε _ _ (by unfold scaleBoard shiftedBoard; fun_prop) measurable_snd
  have eq := gaussian_capped_event_law P A ch η v hv t S ms
  let U := fun θ => law (scaledCells η (gaussianCells (shiftedBoard A ch θ))) {ω | (θ,atStage P ω t)∈S}
  have ub : (∫⁻ θ,U θ ∂ν)≤b := by
    by_cases top : b=⊤
    · exact top ▸ le_top
    refine eq.le.trans ((lintegral_mono fun ω => mul_le_mul_left' (post (atStage Q ω t)) _).trans ?_)
    rw [lintegral_mul_const' _ _ top]
    rw [gaussian_evidence_mean_one Q A ch v hv t,one_mul]
  have split (θ : ι→ℝ) :
      law (scaledCells η (gaussianCells (shiftedBoard A ch θ))) {ω |
        secureReport P f t (scaleBoard η (shiftedBoard A ch θ)) ε (atStage P ω t)} ≤
        D.indicator (fun _ => (1:ℝ≥0∞)) θ + U θ := by
    by_cases hd : θ∈D
    · rw [indicator_of_mem hd]
      exact (prob_le_one).trans le_self_add
    · rw [indicator_of_not_mem hd,zero_add]
      simp [U,S,hd]
  refine (typical_cost_from_capped_security P A ch η ε δ small ok f t ν).trans
    ((lintegral_mono split).trans ?_)
  rw [lintegral_add_left (measurable_const.indicator md),lintegral_indicator md,lintegral_const,
    one_mul,Measure.restrict_apply_univ]
  exact add_le_add_left ub _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
