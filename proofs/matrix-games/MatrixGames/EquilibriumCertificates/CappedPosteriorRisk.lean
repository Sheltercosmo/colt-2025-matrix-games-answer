import MatrixGames.EquilibriumCertificates.AdaptiveGaussianPosterior
import MatrixGames.EquilibriumCertificates.CappedReports
import MatrixGames.EquilibriumCertificates.ShiftedReportRisk

/-! # Frequentist risk from a posterior contradiction

At a fixed stage, a reference-history event has a specified evidence floor.
On those histories, the posterior must either invalidate the reported answer
or incur an exceptional shift. The mixture identity charges the first event
to uniform correctness and the second only on the relevant histories. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

private theorem integrate_pair {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (f : Ω → X) (hf : Measurable f) (S U : Set X)
    (hs : MeasurableSet S) (hu : MeasurableSet U) :
    (∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) (f ω) + U.indicator (fun _ => (1:ℝ≥0∞)) (f ω) ∂μ) =
      μ (f ⁻¹' S) + μ (f ⁻¹' U) := by
  have eq (V : Set X) (mv : MeasurableSet V) :
      (∫⁻ ω, V.indicator (fun _ => (1:ℝ≥0∞)) (f ω) ∂μ) = μ (f ⁻¹' V) := by
    have he (ω : Ω) : V.indicator (fun _ => (1:ℝ≥0∞)) (f ω) =
        (f ⁻¹' V).indicator (fun _ => (1:ℝ≥0∞)) ω := by
      by_cases hv : f ω∈V <;> simp [Set.indicator,hv]
    simp_rw [he]
    simp [lintegral_indicator (mv.preimage hf)]
  have ms : Measurable (fun ω => S.indicator (fun _ => (1:ℝ≥0∞)) (f ω)) := (measurable_const.indicator hs).comp hf
  rw [lintegral_add_left ms,eq S hs,eq U hu]

theorem capped_posterior_risk (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (h : ℝ) (hh : 0<h) (t : ℕ)
    (G : Set Past) (gM : MeasurableSet G)
    (bad excess : Set ((ι → ℝ) × Past)) (bM : MeasurableSet bad) (eM : MeasurableSet excess)
    {w q δ u : ℝ≥0∞}
    (evidence : ∀ y ∈ G, w ≤ gaussianRecordEvidence P A channel h t y)
    (post : ∀ y ∈ G, q ≤
      recordPosterior h (gaussianRecord P A channel t y) {θ | (θ,y) ∈ bad} +
      recordPosterior h (gaussianRecord P A channel t y) {θ | (θ,y) ∈ excess})
    (uniform : ∀ θ, law (gaussianCells (shiftedBoard A channel θ))
        {ω | (θ,atStage P ω t) ∈ bad} ≤ δ)
    (exceptional : (∫⁻ θ, law (gaussianCells (shiftedBoard A channel θ))
        {ω | (θ,atStage P ω t) ∈ excess ∧ atStage P ω t ∈ G}
        ∂Measure.pi fun _ : ι => gaussianShiftPrior h) ≤ u) :
    law (gaussianCells A) {ω | atStage P ω t ∈ G} * w * q ≤ δ+u := by
  let E := excess ∩ Prod.snd ⁻¹' G
  have em : MeasurableSet E := eM.inter (gM.preimage measurable_snd)
  let f (z : (ι → ℝ) × Past) : ℝ≥0∞ :=
    bad.indicator (fun _ => 1) z + E.indicator (fun _ => 1) z
  have fm : Measurable f := (measurable_const.indicator bM).add (measurable_const.indicator em)
  let μ := law (gaussianCells A)
  let N := Measure.pi (fun _ : ι => gaussianShiftPrior h)
  letI := gaussianShiftPrior_probability h hh
  have mixture := spikeSlab_stage_posterior P A channel h hh t f fm
  let a (θ : ι → ℝ) := law (gaussianCells (shiftedBoard A channel θ))
    {ω | (θ,atStage P ω t) ∈ excess ∧ atStage P ω t ∈ G}
  have upper (θ : ι → ℝ) :
      (∫⁻ ω, f (θ,atStage P ω t) ∂law (gaussianCells (shiftedBoard A channel θ))) ≤ δ+a θ := by
    exact (integrate_pair _ (fun ω => (θ,atStage P ω t))
      (measurable_const.prodMk (measurable_atStage P t)) bad E bM em).le.trans
      (add_le_add_right (uniform θ) _)
  have lower (y : Past) (hy : y∈G) :
      q ≤ ∫⁻ θ, f (θ,y) ∂recordPosterior h (gaussianRecord P A channel t y) := by
    have eq : (fun θ : ι → ℝ => (θ,y)) ⁻¹' E = {θ | (θ,y)∈excess} := by
      ext θ
      simp [E,hy]
    have id := integrate_pair (recordPosterior h (gaussianRecord P A channel t y))
      (fun θ : ι → ℝ => (θ,y)) (measurable_id.prodMk measurable_const) bad E bM em
    rw [eq] at id
    exact (post y hy).trans_eq id.symm
  have ref := lintegral_mono (μ:=μ) (f:={ω | atStage P ω t ∈ G}.indicator (fun _ => w*q))
    (g:=fun ω => gaussianRecordEvidence P A channel h t (atStage P ω t) *
      ∫⁻ θ, f (θ,atStage P ω t) ∂recordPosterior h (gaussianRecord P A channel t (atStage P ω t)))
    (fun ω => by
      by_cases hy : atStage P ω t∈G
      · rw [Set.indicator_of_mem (show ω∈{ω | atStage P ω t∈G} from hy)]
        exact mul_le_mul' (evidence _ hy) (lower _ hy)
      · rw [Set.indicator_of_not_mem (show ω∉{ω | atStage P ω t∈G} from hy)]; exact zero_le _)
  have gm : MeasurableSet {ω | atStage P ω t∈G} := gM.preimage (measurable_atStage P t)
  rw [lintegral_indicator gm,lintegral_const,Measure.restrict_apply_univ] at ref
  rw [mul_comm (w*q),←mul_assoc] at ref
  rw [←mixture] at ref
  apply ref.trans ((lintegral_mono upper).trans ?_)
  change (∫⁻ θ, δ+a θ ∂N) ≤ δ+u
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add_left exceptional _

/-- The source algorithm's first recommendation recovered from the prefix of a
possibly augmented tape. Uniform correctness of the source algorithm supplies
the bad-event probability uniformly over every shift. -/
theorem saved_report_posterior_risk (P Q : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (h : ℝ) (hh : 0<h) (H t : ℕ) (Ht : H≤t)
    (samePrefix : ∀ ω, atStage Q ω H=atStage P ω H) (fallback : Answer n m)
    {ε δ : ℝ} (correct : globallyCorrect P 1 ε δ)
    (G : Set Past) (gM : MeasurableSet G) (returned : ∀ y∈G, seenStop P (H+1) (pastPrefix H y))
    (excess : Set ((ι → ℝ) × Past)) (eM : MeasurableSet excess)
    {w q u : ℝ≥0∞}
    (evidence : ∀ y∈G, w≤gaussianRecordEvidence Q A channel h t y)
    (post : ∀ y∈G, q ≤
      recordPosterior h (gaussianRecord Q A channel t y) {θ | ¬Good (shiftedBoard A channel θ) ε
        (validatedReport P fallback H (pastPrefix H y)).1 (validatedReport P fallback H (pastPrefix H y)).2} +
      recordPosterior h (gaussianRecord Q A channel t y) {θ | (θ,y) ∈ excess})
    (exceptional : (∫⁻ θ, law (gaussianCells (shiftedBoard A channel θ))
        {ω | (θ,atStage Q ω t) ∈ excess ∧ atStage Q ω t ∈ G}
        ∂Measure.pi fun _ : ι => gaussianShiftPrior h) ≤ u) :
    law (gaussianCells A) {ω | atStage Q ω t ∈ G} * w * q ≤ ENNReal.ofReal δ + u := by
  let answer (y : Past) := validatedReport P fallback H (pastPrefix H y)
  let bad := {z : (ι→ℝ) × Past | seenStop P (H+1) (pastPrefix H z.2) ∧
    ¬Good (shiftedBoard A channel z.1) ε (answer z.2).1 (answer z.2).2}
  have am : Measurable (fun z : (ι→ℝ) × Past => answer z.2) :=
    ((measurable_validatedReport P fallback H).comp (measurable_pastPrefix H)).comp measurable_snd
  have bm : MeasurableSet bad :=
    ((seenStop_measurable P (H+1)).preimage ((measurable_pastPrefix H).comp measurable_snd)).inter
      (measurable_pair_valid (B:=fun z : (ι→ℝ) × Past => shiftedBoard A channel z.1)
        (by unfold shiftedBoard; fun_prop) am.fst am.snd ε).compl
  apply capped_posterior_risk Q A channel h hh t G gM bad excess bm eM evidence _ _ exceptional
  · intro y hy
    have eq : {θ | (θ,y)∈bad} = {θ | ¬Good (shiftedBoard A channel θ) ε (answer y).1 (answer y).2} := by
      ext θ
      simp only [bad,mem_setOf_eq,returned y hy,true_and]
    rw [eq]
    exact post y hy
  · intro θ
    let B := shiftedBoard A channel θ
    apply (measure_mono (t:=error P B ε) ?_).trans ((correct B (gaussianCells B)).2)
    intro ω hp
    change seenStop P (H+1) (pastPrefix H (atStage Q ω t)) ∧
      ¬Good B ε (answer (atStage Q ω t)).1 (answer (atStage Q ω t)).2 at hp
    obtain ⟨seen,invalid⟩ := hp
    have pref : pastPrefix H (atStage Q ω t)=atStage P ω H := (stage_prefix Q ω Ht).trans (samePrefix ω)
    rw [pref] at seen
    obtain ⟨s,le,first⟩ := (cappedReturn_iff P ω H).mp seen
    refine ⟨s,first,?_⟩
    intro good
    apply invalid
    dsimp only [answer]
    rw [pref,validatedReport_good_firstStop P fallback ω first le good]
    exact good

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
