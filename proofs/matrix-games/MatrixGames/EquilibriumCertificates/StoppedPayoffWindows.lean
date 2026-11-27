import MatrixGames.EquilibriumCertificates.PosteriorPayoffWindows
import MatrixGames.EquilibriumCertificates.StoppedGaussianRareEvents

/-! # Posterior concentration at the actual stopping time -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch
open Real MeasureTheory ProbabilityTheory Set MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def reportWindow (G h w : ℝ) (z : Fin 3→ℝ) (x : Answer n m) :=
  z∈window (estimateL G h (x.1 0) (x.2 0)) (estimateR G h (x.1 0) (x.2 0)) w

theorem reportWindow_m {Ω : Type*} [MeasurableSpace Ω] (G h w : ℝ) (z : Ω→Fin 3→ℝ) (x : Ω→Answer n m)
    (mz : Measurable z) (mx : Measurable x) : MeasurableSet {ω | reportWindow G h w (z ω) (x ω)} := by
  simp only [reportWindow,window,Set.mem_setOf_eq,Set.setOf_and,estimateL,estimateR,slopeEstimate]
  apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) measurable_const

private theorem indicator_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (f : X→Y)
    (mf : Measurable f) (S : Set Y) (hm : MeasurableSet S) (μ : Measure X) :
    ∫⁻ x, S.indicator (fun _ => (1:ℝ≥0∞)) (f x) ∂μ = μ (f ⁻¹' S) := by
  classical
  have eq : (fun x => S.indicator (fun _ => (1:ℝ≥0∞)) (f x))=(f ⁻¹' S).indicator 1 := by
    funext x; by_cases hx : f x∈S <;> simp [Set.indicator,hx]
  rw [eq,lintegral_indicator_one (hm.preimage mf)]

omit [NeZero n] [NeZero m] in
private theorem stage_event (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→Fin 3)
    (v : ℝ≥0) (hv : 0<v) (t : ℕ) (S : Set ((Fin 3→ℝ)×Past)) (ms : MeasurableSet S) :
    let μ z := law (gaussianCells (shiftedBoard A ch z))
    let ν := Measure.pi fun _ : Fin 3 => gaussianReal 0 v
    let records (ω : Tape n m) := gaussianRecord P A ch t (atStage P ω t)
    (∫⁻ z, μ z {ω | (z,atStage P ω t)∈S} ∂ν) =
      ∫⁻ ω, ENNReal.ofReal (normalRecordEvidence v (records ω))*normalRecordPosterior v (records ω)
        {z | (z,atStage P ω t)∈S} ∂law (gaussianCells A) := by
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have eq := gaussian_board_stage_posterior P A ch v hv.ne' t g (measurable_const.indicator ms)
  refine Eq.trans (lintegral_congr fun z => ?_) (eq.trans (lintegral_congr fun ω => ?_))
  · exact (indicator_test _ (measurable_const.prodMk (measurable_atStage P t)) _ ms _).symm
  · exact congrArg (_*·) (indicator_test _ (measurable_id.prodMk measurable_const) _ ms _)

omit [NeZero n] [NeZero m] in
private theorem stage_measurable (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→Fin 3)
    (t : ℕ) (S : Set ((Fin 3→ℝ)×Past)) (ms : MeasurableSet S) :
    Measurable (fun z => law (gaussianCells (shiftedBoard A ch z)) {ω | (z,atStage P ω t)∈S}) := by
  let r (z : Fin 3→ℝ) (ω : Tape n m) := ENNReal.ofReal (recordLikelihood z (gaussianRecord P A ch t (atStage P ω t)))
  let J (z : Fin 3→ℝ) (h : Past) := S.indicator (fun _ => (1:ℝ≥0∞)) (z,h)
  let coords : (Fin 3→ℝ)×Tape n m → (Fin 3→ℝ)×Past := fun p => (p.1,atStage P p.2 t)
  have mpi : Measurable coords := measurable_fst.prodMk ((measurable_atStage P t).comp measurable_snd)
  have joint : Measurable (fun s : (Fin 3→ℝ)×Tape n m => r s.1 s.2 * J s.1 (atStage P s.2 t)) :=
    (ENNReal.measurable_ofReal.comp ((record_joint P A ch t).comp mpi)).mul
    ((measurable_const.indicator ms).comp mpi)
  convert joint.lintegral_prod_right' (ν:=law (gaussianCells A)) using 1
  funext z
  have eq := gaussian_stage_change P A ch z t (J z)
    ((measurable_const.indicator ms).comp (measurable_const.prodMk measurable_id))
  exact ((indicator_test _ (measurable_const.prodMk (measurable_atStage P t)) _ ms _).symm).trans eq

variable (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→Fin 3) (G h w : ℝ)

private def stoppedHist (t : ℕ) := {s : (Fin 3→ℝ)×Past | s.2∈firstAtHistory P t ∧
  reportWindow G h w s.1 (P.advice t s.2)}

private theorem stoppedHist_m (t : ℕ) : MeasurableSet (stoppedHist P G h w t) :=
  ((firstAtHistory_measurable P t).preimage measurable_snd).inter
    (reportWindow_m G h w _ _ measurable_fst ((P.advice_m t).comp measurable_snd))

/-- A recommendation depending on the entire observed history locates both
payoff differences only with probability proportional to the expected number
of observations plus the prior precision. -/
theorem stopped_posterior_windows (v : ℝ≥0) (hv : 0<v) (hw : 0≤w) {T : ℝ} (ht : 0≤T)
    (price : ∀ z, expected P (gaussianCells (shiftedBoard A ch z)) ≤ ENNReal.ofReal T) :
    let μ z := law (gaussianCells (shiftedBoard A ch z))
    let ν := Measure.pi fun _ : Fin 3 => gaussianReal 0 v
    (∫⁻ z, μ z (stoppedWith P (reportWindow G h w z)) ∂ν) ≤
      ENNReal.ofReal ((2*w)^2*((v:ℝ)⁻¹+T)) := by
  classical
  let μ z := law (gaussianCells (shiftedBoard A ch z))
  let ν := Measure.pi fun _ : Fin 3 => gaussianReal 0 v
  let J := stoppedHist P G h w
  let K (t : ℕ) := {s : (Fin 3→ℝ)×Past | s.2∈firstAtHistory P t}
  have mk t : MeasurableSet (K t) := (firstAtHistory_measurable P t).preimage measurable_snd
  let a t z := μ z {ω | (z,atStage P ω t)∈J t}
  let b t z := μ z {ω | (z,atStage P ω t)∈K t}
  have ma t : Measurable (a t) := stage_measurable P A ch t _ (stoppedHist_m ..)
  have mb t : Measurable (b t) := stage_measurable P A ch t _ (mk t)
  have beq t z : b t z=μ z {ω | firstStop P t ω} := by simp only [b,K,Set.mem_setOf_eq,firstAtHistory_iff]
  let f (t : ℕ) := ENNReal.ofReal ((2*w)^2*((v:ℝ)⁻¹+t))
  have each t : (∫⁻ z, a t z ∂ν)≤∫⁻ z, f t*b t z ∂ν := by
    rw [lintegral_const_mul _ (mb _)]
    change (∫⁻ z, μ z {ω | (z,atStage P ω t)∈J t} ∂ν) ≤ f t * (∫⁻ z, μ z {ω | (z,atStage P ω t)∈K t} ∂ν)
    rw [stage_event P A ch v hv t (J t) (stoppedHist_m ..),stage_event P A ch v hv t (K t) (mk t),
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono; intro ω
    let hist := atStage P ω t
    let xs := gaussianRecord P A ch t hist
    have len (j : ℕ) (x : Past) : (gaussianRecord P A ch j x).length=j := by induction j generalizing x <;> simp_all [gaussianRecord]
    haveI : IsProbabilityMeasure (normalRecordPosterior v xs) := by unfold normalRecordPosterior channelPosterior; infer_instance
    change _ * normalRecordPosterior v xs {z | (z,hist)∈J t} ≤ f t*(_ * normalRecordPosterior v xs {z | (z,hist)∈K t})
    rw [mul_left_comm]
    apply mul_le_mul_left'
    by_cases inH : hist∈firstAtHistory P t
    · have eq : {z : Fin 3→ℝ | (z,hist)∈K t}=Set.univ := by ext; simp [K,inH]
      rw [eq,measure_univ,mul_one]
      have q := posterior_windows v hv xs (estimateL G h ((P.advice t hist).1 0) ((P.advice t hist).2 0))
        (estimateR G h ((P.advice t hist).1 0) ((P.advice t hist).2 0)) w hw
      apply (measure_mono (fun _ hx => hx.2)).trans (q.trans_eq ?_)
      dsimp only [xs]; rw [len]
    · have empty : {z : Fin 3→ℝ | (z,hist)∈J t}=∅ := by ext; simp [J,stoppedHist,inH]
      rw [empty,measure_empty]; exact zero_le _
  have sum z : μ z (stoppedWith P (reportWindow G h w z)) = ∑' t, a t z := by
    refine (RareEvents.stopped_measure_sum P (μ z) {x | reportWindow G h w z x}
      (reportWindow_m G h w _ _ measurable_const measurable_id)).trans ?_
    simp only [a,J,stoppedHist,Set.mem_setOf_eq,firstAtHistory_iff]
  change (∫⁻ z, μ z (stoppedWith P (reportWindow G h w z)) ∂ν) ≤ _
  simp_rw [sum]
  rw [lintegral_tsum (fun t => (ma t).aemeasurable)]
  apply (ENNReal.tsum_le_tsum each).trans
  rw [←lintegral_tsum (fun t => (measurable_const.mul (mb t)).aemeasurable)]
  have point (z : Fin 3→ℝ) : (∑' t, f t*b t z) ≤ ENNReal.ofReal ((2*w)^2*((v:ℝ)⁻¹+T)) := by
    have m := RareEvents.stopping_strata_sum P (μ z)
    have tm := (RareEvents.stopping_strata_cost P (gaussianCells (shiftedBoard A ch z))).trans (price z)
    change (∑' t : ℕ,(t:ℝ≥0∞)*μ z {ω | firstStop P t ω})≤ENNReal.ofReal T at tm
    simp_rw [←beq] at m tm
    have eq (t : ℕ) : f t*b t z = (ENNReal.ofReal ((2*w)^2)*ENNReal.ofReal ((v:ℝ)⁻¹))*b t z+
        ENNReal.ofReal ((2*w)^2)*((t:ℝ≥0∞)*b t z) := by
      simp only [f,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_add (by positivity : 0≤(v:ℝ)⁻¹) (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]; ring
    simp_rw [eq]
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    refine (add_le_add (mul_le_mul_left' m _) (mul_le_mul_left' tm _)).trans_eq ?_
    rw [mul_one,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_add (by positivity) ht,mul_add]
  exact (lintegral_mono point).trans_eq (by simp [ν])
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch

