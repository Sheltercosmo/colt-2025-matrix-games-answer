import MatrixGames.EquilibriumCertificates.AdaptiveObservationLaw

/-! Finite-transcript change of measure for the adaptive experiment. The density
is computed only at the cells actually read, with decisions reconstructed from
the private seed and the preceding observed payoffs. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

variable {n m : ℕ} {A B : Fin n → Fin m → ℝ} {c c' : ℝ≥0}

def pastPrefix (t : ℕ) (h : Past) : Past := (h.1,fun j => if j < t then h.2 j else 0)

theorem measurable_pastPrefix (t : ℕ) : Measurable (pastPrefix t) := by
  apply measurable_fst.prodMk
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j<t
  · simpa [pastPrefix,h] using (measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : Past → _))
  · simp [pastPrefix,h,measurable_const]

private theorem past_unread (P : Rule n m) (ω : Tape n m) (t j : ℕ) (h : t ≤ j) :
    history P ω t j = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simpa [history,Function.update_of_ne (show j≠t by omega)] using ih (by omega)

theorem pastPrefix_append_stage (P : Rule n m) (ω : Tape n m) (t : ℕ) (y : ℝ) :
    pastPrefix t (appendObservation t (atStage P ω t) y) = atStage P ω t := by
  refine Prod.ext (by rfl) ?_
  funext j
  by_cases h : j<t
  · simp [pastPrefix,appendObservation,h,Function.update_of_ne (Nat.ne_of_lt h)]
  · simp [pastPrefix,atStage,h,past_unread P ω t j (le_of_not_gt h)]

noncomputable def transcriptDensity (P : Rule n m) (d : Cell n m → ℝ → ℝ≥0∞) :
    ℕ → Past → ℝ≥0∞
  | 0, _ => 1
  | t+1, h =>
    let old := pastPrefix t h
    transcriptDensity P d t old * d (P.cell t old) (h.2 t)

theorem measurable_transcriptDensity (P : Rule n m) {d : Cell n m → ℝ → ℝ≥0∞}
    (hd : ∀ a, Measurable (d a)) (t : ℕ) : Measurable (transcriptDensity P d t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hpair := ((P.cell_m t).comp (measurable_pastPrefix t)).prodMk
      ((measurable_pi_apply t).comp (measurable_snd : Measurable (Prod.snd : Past → _)))
    have select : Measurable (fun z : Cell n m × ℝ => d z.1 z.2) :=
      (measurable_from_prod_countable (f := fun z : ℝ × Cell n m => d z.2 z.1) hd).comp measurable_swap
    exact (ih.comp (measurable_pastPrefix t)).mul (select.comp hpair)

private theorem marginalStepMeasurable (P : Rule n m) (E : CellLaws B c') (t : ℕ)
    {f : Past → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun h => ∫⁻ y, f (appendObservation t h y) ∂E.marginal (P.cell t h)) := by
  let f' (a : Cell n m) (h : Past) := ∫⁻ y, f (appendObservation t h y) ∂E.marginal a
  have h (a) : Measurable (f' a) := by
    letI := E.probability a
    exact (hf.comp (measurable_append t)).lintegral_prod_right'
  exact (measurable_from_prod_countable (f := fun z : Past × Cell n m => f' z.2 z.1) h).comp
    (measurable_id.prodMk (P.cell_m t))

private theorem zero_history_integral (P : Rule n m) (E : CellLaws A c)
    (f : Past → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (atStage P ω 0) ∂law E) =
      ∫⁻ u, f (u,fun _ => 0) ∂volume.restrict (Ioc (0:ℝ) 1) := by
  have hh : Measurable (fun u : ℝ => f (u,fun _ => 0)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ ω : Tape n m, (fun u : ℝ => f (u,fun _ => 0)) (ω none) ∂law E) = _
  rw [← lintegral_map hh (measurable_pi_apply (none : Index n m)), marginal_map]
  rfl

theorem transcript_change_of_measure (P : Rule n m) (E : CellLaws A c) (F : CellLaws B c')
    (d : Cell n m → ℝ → ℝ≥0∞) (hd : ∀ a, Measurable (d a))
    (hEF : ∀ a, F.marginal a = (E.marginal a).withDensity (d a)) (t : ℕ)
    (f : Past → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (atStage P ω t) ∂law F) =
      ∫⁻ ω, transcriptDensity P d t (atStage P ω t) * f (atStage P ω t) ∂law E := by
  induction t generalizing f with
  | zero => simp only [transcriptDensity,one_mul,zero_history_integral P _ f hf]
  | succ t ih =>
    let G (h : Past) := ∫⁻ y, f (appendObservation t h y) ∂F.marginal (P.cell t h)
    have hG : Measurable G := marginalStepMeasurable P F t hf
    let Q (h : Past) := transcriptDensity P d (t+1) h * f h
    have hQ : Measurable Q := (measurable_transcriptDensity P hd _).mul hf
    change _ = ∫⁻ ω, Q (atStage P ω (t+1)) ∂law E
    rw [stage_lintegral P F t f hf, stage_lintegral P E t Q hQ]
    change (∫⁻ h, G h ∂(law F).map (fun ω => atStage P ω t)) = _
    rw [lintegral_map hG (measurable_atStage P t), ih G hG,
      lintegral_map (marginalStepMeasurable P E t hQ) (measurable_atStage P t)]
    apply lintegral_congr
    intro ω
    let h := atStage P ω t
    let a := P.cell t h
    change transcriptDensity P d t h * (∫⁻ y, f (appendObservation t h y) ∂F.marginal a) =
      ∫⁻ y, Q (appendObservation t h y) ∂E.marginal a
    have hfy : Measurable (fun y => f (appendObservation t h y)) :=
      (hf.comp (measurable_append t)).comp measurable_prodMk_left
    rw [hEF, lintegral_withDensity_eq_lintegral_mul _ (hd a) hfy]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ ((hd a).mul hfy)]
    apply lintegral_congr
    intro y
    dsimp only [Q,transcriptDensity]
    rw [show pastPrefix t (appendObservation t h y) = h from pastPrefix_append_stage P ω t y]
    simp [appendObservation,a,mul_assoc]

theorem stage_prefix (P : Rule n m) (ω : Tape n m) {u t : ℕ} (hut : u ≤ t) :
    pastPrefix u (atStage P ω t) = atStage P ω u := by
  refine Prod.ext (by rfl) ?_
  funext j
  by_cases hj : j<u
  · simp only [pastPrefix,hj,ite_true,atStage]
    rw [history_recorded P ω hj,history_recorded P ω (lt_of_lt_of_le hj hut)]
  · simp [pastPrefix,hj,atStage,past_unread P ω u j (le_of_not_gt hj)]

def firstAtHistory (P : Rule n m) (t : ℕ) : Set Past :=
  {h | P.halt t h = true ∧ ∀ j : Fin t, P.halt j (pastPrefix j h) ≠ true}

theorem firstAtHistory_measurable (P : Rule n m) (t : ℕ) : MeasurableSet (firstAtHistory P t) := by
  have hj (j : Fin t) : MeasurableSet {h | P.halt j (pastPrefix j h) ≠ true} :=
    (((P.halt_m j).comp (measurable_pastPrefix j)) (measurableSet_singleton true)).compl
  change MeasurableSet ({h | P.halt t h = true} ∩ {h | ∀ j : Fin t, P.halt j (pastPrefix j h) ≠ true})
  rw [Set.setOf_forall]
  exact ((P.halt_m t) (measurableSet_singleton true)).inter (MeasurableSet.iInter hj)

theorem firstAtHistory_iff (P : Rule n m) (t : ℕ) (ω : Tape n m) :
    atStage P ω t ∈ firstAtHistory P t ↔ firstStop P t ω := by
  simp [firstAtHistory,firstStop,stops,stage_prefix P ω (Nat.le_of_lt (Fin.isLt _))]

/-- The stopped change-of-measure identity is expressed in disjoint first-stop
strata. Summing these equalities over times up to a cap applies to every payoff
or failure event of a procedure returning before that cap. -/
theorem firstStop_change_of_measure (P : Rule n m) (E : CellLaws A c) (F : CellLaws B c')
    (d : Cell n m → ℝ → ℝ≥0∞) (hd : ∀ a, Measurable (d a))
    (hEF : ∀ a, F.marginal a = (E.marginal a).withDensity (d a)) (t : ℕ)
    (g : Past → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω in {ω | firstStop P t ω}, g (atStage P ω t) ∂law F) =
    ∫⁻ ω in {ω | firstStop P t ω},
        transcriptDensity P d t (atStage P ω t) * g (atStage P ω t) ∂law E := by
  classical
  have ms : MeasurableSet {ω | firstStop P t ω} := by
    convert (measurable_atStage P t) (firstAtHistory_measurable P t) using 1
    ext ω
    exact (firstAtHistory_iff P t ω).symm
  rw [← lintegral_indicator ms, ← lintegral_indicator ms]
  have hh := transcript_change_of_measure P E F d hd hEF t
    ((firstAtHistory P t).indicator g) (hg.indicator (firstAtHistory_measurable P t))
  change (∫⁻ ω, _ ∂law F) = ∫⁻ ω, _ ∂law E
  convert hh using 1
  · apply lintegral_congr; intro ω
    by_cases hw : firstStop P t ω <;> simp [Set.indicator,firstAtHistory_iff,hw]
  · apply lintegral_congr; intro ω
    by_cases hw : firstStop P t ω <;> simp [Set.indicator,firstAtHistory_iff,hw]

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
