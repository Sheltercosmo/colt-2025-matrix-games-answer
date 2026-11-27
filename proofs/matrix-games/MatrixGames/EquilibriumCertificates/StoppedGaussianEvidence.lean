import MatrixGames.EquilibriumCertificates.AdaptiveGaussianLikelihood

/-! # Stopped evidence on the actual payoff-observation tapes -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section

variable {n m : ℕ} {ι : Type*}

/-- The algorithm reads another observation iff it has not halted at this or any
earlier stage. Truncation at `T` is implemented by performing just `T` updates. -/
def readsAt (P : Rule n m) (t : ℕ) (x : Past) : Prop :=
  ∀ j : Fin (t+1), P.halt j (pastPrefix j x) ≠ true

theorem readsAt_measurable (P : Rule n m) (t : ℕ) : MeasurableSet (readsAt P t) := by
  change MeasurableSet {x | ∀ j : Fin (t+1), P.halt j (pastPrefix j x) ≠ true}
  rw [Set.setOf_forall]
  exact .iInter (fun j => (((P.halt_m j).comp (measurable_pastPrefix j))
    (measurableSet_singleton true)).compl)

theorem readsAt_stage_iff (P : Rule n m) (t : ℕ) (ω : Tape n m) :
    readsAt P t (atStage P ω t) ↔ ∀ j : Fin (t+1), ¬stops P j ω := by
  unfold readsAt stops
  apply forall_congr'
  intro j
  rw [stage_prefix P ω (by omega : (j:ℕ) ≤ t)]

/-- A particular channel receives a sample at this stage. -/
def usesChannel (P : Rule n m) (channel : Cell n m → ι) (i : ι) (t : ℕ) (x : Past) : Prop :=
  readsAt P t x ∧ channel (P.cell t x) = i

theorem usesChannel_measurable (P : Rule n m) (channel : Cell n m → ι) (i : ι) (t : ℕ) :
    MeasurableSet (usesChannel P channel i t) :=
  (readsAt_measurable P t).inter ((P.cell_m t) (Set.toFinite {a | channel a = i}).measurableSet)

/-- Sample count and centered sum of a channel. They are left untouched after
the first stop even when the full underlying tape contains further samples. -/
def stoppedChannelStats (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι) (i : ι) :
    ℕ → Past → ℕ × ℝ := by
  classical
  exact fun t => Nat.rec (fun _ => (0,0)) (fun t prev x =>
    let old := pastPrefix t x
    let s := prev old
    let a := P.cell t old
    if usesChannel P channel i t old then (s.1+1, s.2+(x.2 t - A a.1 a.2)) else s) t

theorem measurable_stoppedChannelStats (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (i : ι) (t : ℕ) : Measurable (stoppedChannelStats P A channel i t) := by
  classical
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have old := measurable_pastPrefix t
    have a := (P.cell_m t).comp old
    have s := ih.comp old
    have w := (measurable_of_countable (f := fun b : Cell n m => A b.1 b.2)).comp a
    have y := (measurable_pi_apply t).comp (measurable_snd : Measurable (Prod.snd : Past → _))
    exact (((measurable_fst.comp s).add_const 1).prodMk
      ((measurable_snd.comp s).add (y.sub w))).ite (old (usesChannel_measurable P channel i t)) s

theorem stoppedStats_empty (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι) (i : ι)
    (t : ℕ) (x : Past) :
    (stoppedChannelStats P A channel i t x).1 = 0 → (stoppedChannelStats P A channel i t x).2 = 0 := by
  classical
  induction t generalizing x with
  | zero => simp [stoppedChannelStats]
  | succ t ih =>
    by_cases e : usesChannel P channel i t (pastPrefix t x)
    · simp [stoppedChannelStats,e]
    · simpa only [stoppedChannelStats,Nat.rec,if_neg e] using ih (pastPrefix t x)

private theorem prefix_append (t : ℕ) (x : Past) (y : ℝ) :
    pastPrefix t (appendObservation t x y) = pastPrefix t x := by
  refine Prod.ext (by rfl) ?_
  funext j
  by_cases hj : j<t
  · simp [pastPrefix,appendObservation,hj,Function.update_of_ne (Nat.ne_of_lt hj)]
  · simp [pastPrefix,hj]

/-- Clamped positive part of the one-channel potential. -/
def evidencePotential (h : ℝ) (s : ℕ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (channelPotential h s.1 s.2 + (13*(s.1:ℝ)+h))

private theorem potential_measurable (h : ℝ) : Measurable (evidencePotential h) := by
  unfold evidencePotential channelPotential
  fun_prop

private theorem potential_gaussian_step (h : ℝ) (hh : 0<h) (s : ℕ × ℝ)
    (hz : s.1=0 → s.2=0) (a : ℝ) :
    evidencePotential h s ≤ ∫⁻ y, evidencePotential h (s.1+1, s.2+(y-a)) ∂gaussianReal a 1 := by
  let Ψ := fun y => channelPotential h ((s.1:ℝ)+1) y + (13*((s.1:ℝ)+1)+h)
  have hi : Integrable Ψ (gaussianReal s.2 1) :=
    (integrable_channelPotential _ _ _).add (integrable_const _)
  have step : channelPotential h s.1 s.2 - 13 ≤
      ∫ y, channelPotential h ((s.1:ℝ)+1) y ∂gaussianReal s.2 1 := by
    rcases Nat.eq_zero_or_pos s.1 with h0|hk
    · simpa [h0,hz h0] using gaussianChannel_firstStep h
    · exact gaussianChannel_oneStep _ _ _ hh.le (by exact_mod_cast hk)
  have E : evidencePotential h s ≤ ∫⁻ y, ENNReal.ofReal (Ψ y) ∂gaussianReal s.2 1 := by
    apply le_trans _ (ofReal_integral_le_positivePart hi)
    apply ENNReal.ofReal_le_ofReal
    unfold Ψ
    rw [integral_add (integrable_channelPotential _ _ _) (integrable_const _)]
    simp only [integral_const,measureReal_univ_eq_one,one_smul]
    linarith
  have lawmap : (gaussianReal a 1).map (fun x => x+(s.2-a)) = gaussianReal s.2 1 := by
    convert gaussianReal_map_add_const (μ:=a) (v:=1) (s.2-a) using 2
    ring
  have mΨ : Measurable (fun y => ENNReal.ofReal (Ψ y)) := by
    unfold Ψ channelPotential
    fun_prop
  have mt : Measurable (fun x : ℝ => x+(s.2-a)) := by fun_prop
  rw [← lawmap,lintegral_map mΨ mt] at E
  refine E.trans_eq ?_
  apply lintegral_congr
  intro y
  simp [Ψ,evidencePotential,show y+(s.2-a)=s.2+(y-a) by ring]

private theorem tapedPotential (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (i : ι) (h : ℝ) (hh : 0<h) (T : ℕ) :
    ENNReal.ofReal h ≤ ∫⁻ ω, evidencePotential h (stoppedChannelStats P A channel i T (atStage P ω T))
      ∂law (gaussianCells A) := by
  classical
  let E := gaussianCells A
  let V (t : ℕ) (x : Past) := evidencePotential h (stoppedChannelStats P A channel i t x)
  have vm (t : ℕ) : Measurable (V t) :=
    (potential_measurable h).comp (measurable_stoppedChannelStats P A channel i t)
  change _ ≤ ∫⁻ ω, V T (atStage P ω T) ∂law E
  induction T with
  | zero =>
    simp [V,stoppedChannelStats,evidencePotential,channelPotential]
  | succ t ih =>
    apply ih.trans
    rw [stage_lintegral P E t _ (vm (t+1)), ← lintegral_map (vm t) (measurable_atStage P t)]
    have fixed : ∀ᵐ x ∂(law E).map (fun ω => atStage P ω t), pastPrefix t x = x := by
      apply (ae_map_iff (μ := law E) (p := fun x => pastPrefix t x = x)
        (measurable_atStage P t).aemeasurable (measurableSet_eq_fun
        (measurable_pastPrefix t) measurable_id)).2
      exact ae_of_all _ (fun ω => stage_prefix P ω (le_refl t))
    apply lintegral_mono_ae
    filter_upwards [fixed] with x hx
    have old (y : ℝ) : pastPrefix t (appendObservation t x y) = x := (prefix_append t x y).trans hx
    have last (y : ℝ) : (appendObservation t x y).2 t = y := by simp [appendObservation]
    let a := P.cell t x
    let s := stoppedChannelStats P A channel i t x
    by_cases uses : usesChannel P channel i t x
    · refine (potential_gaussian_step h hh s (stoppedStats_empty P A channel i t x) (A a.1 a.2)).trans_eq ?_
      apply lintegral_congr
      intro y
      congr 1
      simp [V,s,a,stoppedChannelStats,old,uses,last]
    · have same (y : ℝ) : V (t+1) (appendObservation t x y) = V t x := by
        simp [V,stoppedChannelStats,old,uses]
      change V t x ≤ ∫⁻ y, V (t+1) (appendObservation t x y) ∂gaussianReal (A a.1 a.2) 1
      simp_rw [same]
      simp

variable [Fintype ι]

/-- The product of the channel evidences, using the count and sum at the earlier
of the cap and the first stop. -/
def stoppedRecordEvidence (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (h : ℝ) (T : ℕ) (x : Past) : ℝ :=
  ∏ i, spikeSlabEvidence h (stoppedChannelStats P A channel i T x).1
    (stoppedChannelStats P A channel i T x).2

/-- Total number of observed channel samples up to the capped stop. -/
def stoppedSampleCount (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (T : ℕ) (x : Past) : ℕ := ∑ i, (stoppedChannelStats P A channel i T x).1

/-- Under the actual Gaussian tape law the reverse log-evidence cost is at most
`(7/2)/h` per expected sample through the bounded stop. The quantity integrated on
the right is nonnegative, and the common offset avoids signed integrals. -/
theorem taped_stopped_logEvidence (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (h : ℝ) (hh : 0<h) (T : ℕ) :
    ENNReal.ofReal ((Fintype.card ι : ℝ)*h) ≤
      ∫⁻ ω, ENNReal.ofReal (4*h*Real.log (stoppedRecordEvidence P A channel h T (atStage P ω T)) +
        14*(stoppedSampleCount P A channel T (atStage P ω T):ℝ) + (Fintype.card ι:ℝ)*h)
        ∂law (gaussianCells A) := by
  classical
  let s (i : ι) (ω : Tape n m) := stoppedChannelStats P A channel i T (atStage P ω T)
  have sm (i : ι) : Measurable (s i) :=
    (measurable_stoppedChannelStats P A channel i T).comp (measurable_atStage P T)
  have sCab (i : ι) := tapedPotential P A channel i h hh T
  calc
    _ = ∑ _i : ι, ENNReal.ofReal h := by
      simp [ENNReal.ofReal_mul (show 0 ≤ (Fintype.card ι:ℝ) by positivity),nsmul_eq_mul]
    _ ≤ ∑ i : ι, ∫⁻ ω, evidencePotential h (s i ω) ∂law (gaussianCells A) :=
      Finset.sum_le_sum (fun i _ => sCab i)
    _ = ∫⁻ ω, ∑ i, evidencePotential h (s i ω) ∂law (gaussianCells A) :=
      (lintegral_finset_sum _ (fun i _ => (potential_measurable h).comp (sm i))).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      let C (i : ι) := 4*h*Real.log (spikeSlabEvidence h (s i ω).1 (s i ω).2) + 14*((s i ω).1:ℝ)+h
      have hc (i : ι) : 0 ≤ C i := (stoppedEvidenceCharge_nonneg h hh.le _ _).trans (charge_le_spikeSlab h hh _ _)
      calc
        _ ≤ ∑ i, ENNReal.ofReal (C i) := by
          apply Finset.sum_le_sum
          intro i _
          apply ENNReal.ofReal_le_ofReal
          apply le_trans _ (charge_le_spikeSlab h hh _ _)
          unfold channelPotential stoppedEvidenceCharge
          have : 0 ≤ (s i ω).2^4/(3*((s i ω).1:ℝ)) := by positivity
          linarith
        _ = ENNReal.ofReal (∑ i, C i) := (ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i)).symm
        _ = _ := by
          unfold C stoppedRecordEvidence stoppedSampleCount
          dsimp only
          rw [Real.log_prod Finset.univ (fun i => spikeSlabEvidence h (s i ω).1 (s i ω).2)
            (fun i _ => (spikeSlab_pos _ hh _ _).ne')]
          simp [s,Finset.sum_add_distrib,Finset.mul_sum,Nat.cast_sum]
variable [DecidableEq ι]

omit [Fintype ι] in
theorem stoppedStats_match_record (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (i : ι) (t : ℕ) (ω : Tape n m)
    (alive : ∀ j : Fin t, ¬stops P j ω) :
    stoppedChannelStats P A channel i t (atStage P ω t) =
      let xs := gaussianRecord P A channel t (atStage P ω t)
      (recordCount xs i, recordSum xs i) := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun j => alive ⟨j,by omega⟩)
    have active := (readsAt_stage_iff P t ω).2 alive
    let a := P.cell t (atStage P ω t)
    by_cases eq : i = channel a
    · have yes : usesChannel P channel i t (atStage P ω t) := ⟨active,eq.symm⟩
      subst i
      simp only [stoppedChannelStats,Nat.rec,gaussianRecord,
        stage_prefix P ω (Nat.le_succ t),if_pos yes,recordCount,recordSum]
      change ((stoppedChannelStats P A channel (channel a) t (atStage P ω t)).1+1,
        (stoppedChannelStats P A channel (channel a) t (atStage P ω t)).2+_) = _
      rw [prev]
      simp [a]
    · have no : ¬usesChannel P channel i t (atStage P ω t) := fun x => eq x.2.symm
      simp only [stoppedChannelStats,Nat.rec,gaussianRecord,stage_prefix P ω (Nat.le_succ t),
        if_neg no,recordCount,recordSum]
      simpa [a,Function.update_of_ne eq] using prev

omit [Fintype ι] [DecidableEq ι] in
theorem stoppedStats_after_stop (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (i : ι) {s : ℕ} (ω : Tape n m) (stop : stops P s ω)
    (T : ℕ) (le : s ≤ T) :
    stoppedChannelStats P A channel i T (atStage P ω T) =
      stoppedChannelStats P A channel i s (atStage P ω s) := by
  classical
  induction T with
  | zero =>
    have : s = 0 := by omega
    subst s; rfl
  | succ t ih =>
    by_cases e : s = t+1
    · subst s; rfl
    have le' : s ≤ t := by omega
    have no : ¬usesChannel P channel i t (atStage P ω t) :=
      fun x => ((readsAt_stage_iff P t ω).1 x.1 ⟨s,by omega⟩) stop
    simpa only [stoppedChannelStats,Nat.rec,stage_prefix P ω (Nat.le_succ t), if_neg no] using ih le'

/-- The product on the stopped tape is precisely the transcript mixture likelihood
on each actual first-stop stratum, for every later cap. -/
theorem stoppedEvidence_firstStop (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (h : ℝ) {s T : ℕ} (ω : Tape n m) (stop : firstStop P s ω)
    (le : s ≤ T) :
    ENNReal.ofReal (stoppedRecordEvidence P A channel h T (atStage P ω T)) =
      gaussianRecordEvidence P A channel h s (atStage P ω s) := by
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [stoppedStats_after_stop P A channel i ω stop.1 T le,
      stoppedStats_match_record P A channel i s ω stop.2]

/-- Summed channel counts equal the number of queries up to the cap.
Each time contributes one iff the procedure has not yet stopped. -/
theorem stoppedSampleCount_eq (P : Rule n m) (A : Fin n → Fin m → ℝ) (channel : Cell n m → ι)
    (T : ℕ) (ω : Tape n m) :
    stoppedSampleCount P A channel T (atStage P ω T) =
      ∑ t ∈ Finset.range T, @ite ℕ (readsAt P t (atStage P ω t)) (Classical.propDecidable _) 1 0 := by
  classical
  induction T with
  | zero => simp [stoppedSampleCount,stoppedChannelStats]
  | succ t ih =>
    rw [Finset.sum_range_succ,← ih]
    let a := P.cell t (atStage P ω t)
    unfold stoppedSampleCount
    by_cases active : readsAt P t (atStage P ω t)
    · rw [if_pos active]
      have updates : ∀ i, (stoppedChannelStats P A channel i (t+1) (atStage P ω (t+1))).1 =
          (stoppedChannelStats P A channel i t (atStage P ω t)).1 +
            (if i = channel a then 1 else 0) := by
        intro i
        by_cases e : i = channel a
        · have use : usesChannel P channel i t (atStage P ω t) := ⟨active,e.symm⟩
          simp only [stoppedChannelStats,Nat.rec,stage_prefix P ω (Nat.le_succ t),if_pos use,if_pos e]
        · have nuse : ¬usesChannel P channel i t (atStage P ω t) := fun x => e x.2.symm
          simp [stoppedChannelStats,stage_prefix P ω (Nat.le_succ t),nuse,e]
      simp_rw [updates]
      simp [Finset.sum_add_distrib]
    · have nuse (i : ι) : ¬usesChannel P channel i t (atStage P ω t) := fun x => active x.1
      simp [stoppedChannelStats,stage_prefix P ω (Nat.le_succ t),active,nuse]
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
