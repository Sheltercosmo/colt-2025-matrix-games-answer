import MatrixGames.EquilibriumCertificates.PaidProgramComparison
import MatrixGames.EquilibriumCertificates.PaidOracleIntegration

/-! Equivalence, up to one uniform report-rounding error, of compact plan laws
and bounded empirical output lotteries in the actual finite observation experiment. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory Set FiniteExperiment FiniteExperiment.PaidOracle Behavioral ReportLottery
open scoped ENNReal
noncomputable section
variable {n m N H : ℕ} {Y Ω : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Ω]
abbrev BoardPlans (n m : ℕ) (Y : Type*) := Tables n m Y (SimplexReport n m)
variable [OpensMeasurableSpace (BoardPlans n m Y)]

def programScore (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : Measure Ω) (A : Fin n→Fin m→ℝ)
    (ν : Cell n m→Measure (Option Y)) (ε : ℝ) (U : ℕ) (err : Bool) :=
  ∫⁻ w,rawScore A ε U err (lastRecord P H w.2 w.1) ∂(Measure.pi fun t : Slots n m H => ν t.2).prod μ

theorem error_score (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : Measure Ω) (A : Fin n→Fin m→ℝ)
    (ν : Cell n m→Measure (Option Y)) (ε : ℝ) (U : ℕ) :
    programScore P H μ A ν ε U true=((Measure.pi fun t : Slots n m H => ν t.2).prod μ)
      ((fun w => lastRecord P H w.2 w.1) ⁻¹' directBad A ε) := by
  let X := fun w : BinTable n m H Y × Ω => lastRecord P H w.2 w.1
  have eq (w) : rawScore A ε U true (X w)= (X ⁻¹' directBad A ε).indicator (fun _ => (1:ℝ≥0∞)) w := by
    classical
    simp [rawScore,Set.indicator_apply]
  change (∫⁻ w, rawScore A ε U true (X w) ∂_)=_
  simp_rw [eq]
  rw [lintegral_indicator ((lastRecord_m P H) (directBad_m A ε))]
  simp

theorem paid_score (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin n→Fin m→ℝ) (ν : Cell n m→Measure (Option Y)) [∀ q, IsProbabilityMeasure (ν q)]
    (ε : ℝ) (U : ℕ) :
    programScore P H μ A ν ε U false =
      ENNReal.ofReal (∫ w,charged U (lastRecord P H w.2 w.1) ∂(Measure.pi fun t : Slots n m H => ν t.2).prod μ) :=
  (charge_lintegral P H _ U).symm

def boardProgram : Program n m Y (BoardPlans n m Y) (Report n m) :=
  decodeProgram asAnswer ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))

theorem compact_score (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)] (μ : ProbabilityMeasure (BoardPlans n m Y))
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (H : ℕ) :
    programScore boardProgram H μ A ν ε U err =
      chargeLaw (binEnvironment ν A ε) U err H [] Set.univ μ := by
  let E := binEnvironment ν A ε
  letI : IsProbabilityMeasure (μ:Measure (BoardPlans n m Y)) := μ.2
  letI : IsFiniteMeasure (μ:Measure (BoardPlans n m Y)) := ⟨by rw [measure_univ]; norm_num⟩
  letI : SigmaFinite (μ:Measure (BoardPlans n m Y)) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (μ:Measure (BoardPlans n m Y)) := inferInstance
  have closed : IsClosed E.good := compact_report_good A ε
  rw [charge_as_integral E closed (Nat.cast_nonneg U)]
  unfold programScore
  have meas : Measurable (fun w : BinTable n m H Y × BoardPlans n m Y => rawScore A ε U err (lastRecord boardProgram H w.2 w.1)) :=
    (rawScore_m A ε U err).comp (lastRecord_m boardProgram H)
  rw [lintegral_prod_symm (μ:=Measure.pi fun t : Slots n m H => ν t.2)
    (ν:=(μ:Measure (BoardPlans n m Y))) _ meas.aemeasurable]
  exact lintegral_congr (fun p => decoded_integral ν A ε U err H p)

theorem mapped_score [NeZero n] [NeZero m] (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Program n m Y Ω (Report n m))
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (H : ℕ) :
    chargeLaw (binEnvironment ν A ε) U err H [] Set.univ (μ.map (encodeProgram P repair))≤
      programScore P H μ A ν ε U err := by
  let E := binEnvironment ν A ε
  have closed : IsClosed E.good := compact_report_good A ε
  rw [charge_as_integral E closed (Nat.cast_nonneg U),
    lintegral_map (charge_measurable E closed (Nat.cast_nonneg U) err H) (encodeProgram_m P repair_m)]
  unfold programScore
  have meas : Measurable (fun w : BinTable n m H Y × Ω => rawScore A ε U err (lastRecord P H w.2 w.1)) :=
    (rawScore_m A ε U err).comp (lastRecord_m P H)
  rw [lintegral_prod_symm _ meas.aemeasurable]
  exact lintegral_mono (fun z => encoded_integral ν A ε U err H P z)

/-- One rounded public table simultaneously serves all boards and all symbol laws
at the same cost, with a single additive accuracy loss in the direct-error bound. -/
theorem compact_to_public (μ : ProbabilityMeasure (BoardPlans n m Y)) (H : ℕ)
    {ε γ : ℝ} (ep : 0<ε) (gp : 0<γ) (en : enough n m N γ) :
    ∃ T : Public (Cell n m) Y n m N H, ∀ (A : Fin n→Fin m→ℝ) (ν : Cell n m→Measure (Option Y))
      [∀ q,IsProbabilityMeasure (ν q)] (U : ℕ),
      let E := binEnvironment ν A ε
      ENNReal.ofReal (observableCost T (fun t => ν t.2) ε U)=chargeLaw E U false H [] Set.univ μ ∧
      ENNReal.ofReal (observableRisk T (fun t => ν t.2) (.failure A) ε)≤chargeLaw E U true H [] Set.univ μ+ENNReal.ofReal γ := by
  obtain ⟨T,ht⟩ := finite_table_forward boardProgram H μ ep gp en
  refine ⟨T,fun A ν _ U => ?_⟩
  obtain ⟨er,co⟩ := ht (fun t => ν t.2)
  constructor
  · rw [←compact_score ν μ A ε U false H,paid_score,co]
  · let P := boardProgram (n:=n) (m:=m) (Y:=Y)
    let X := fun w : BinTable n m H Y × BoardPlans n m Y => lastRecord P H w.2 w.1
    let ρ := (Measure.pi fun t : Slots n m H => ν t.2).prod (μ:Measure (BoardPlans n m Y))
    have seteq : {w | test (.failure A) ε (X w).1 (X w).2}=X ⁻¹' directBad A ε := by ext w; exact failed_probe A ε _
    have prob := er (.failure A)
    change |observableRisk T (fun t => ν t.2) (.failure A) ε - ρ.real {w | test (.failure A) ε (X w).1 (X w).2}| ≤ γ at prob
    rw [seteq] at prob
    have upper := sub_le_iff_le_add'.mp (abs_le.mp prob).2
    rw [←compact_score ν μ A ε U true H,error_score]
    refine (ENNReal.ofReal_le_ofReal upper).trans_eq ?_
    exact (ENNReal.ofReal_add measureReal_nonneg gp.le).trans (congrArg (·+ENNReal.ofReal γ)
      (ENNReal.ofReal_toReal (measure_ne_top _ _)))

theorem public_to_compact [NeZero n] [NeZero m] (hN : 0<N) (T : Public (Cell n m) Y n m N H) :
    ∃ μ : ProbabilityMeasure (BoardPlans n m Y), ∀ (A : Fin n→Fin m→ℝ) (ν : Cell n m→Measure (Option Y))
      [∀ q,IsProbabilityMeasure (ν q)] (ε : ℝ) (U : ℕ),
      let E := binEnvironment ν A ε
      chargeLaw E U false H [] Set.univ μ≤ENNReal.ofReal (observableCost T (fun t => ν t.2) ε U) ∧
      chargeLaw E U true H [] Set.univ μ≤ENNReal.ofReal (observableRisk T (fun t => ν t.2) (.failure A) ε) := by
  let P := execute hN T
  let f := encodeProgram P repair
  have mf : Measurable f := encodeProgram_m P repair_m
  let μ : ProbabilityMeasure (BoardPlans n m Y) := ⟨(seedsLaw H).map f,isProbabilityMeasure_map mf.aemeasurable⟩
  refine ⟨μ,fun A ν _ ε U => ⟨?_,?_⟩⟩
  · exact (mapped_score ν (seedsLaw H) P A ε U false H).trans_eq (by rw [paid_score,(finite_table_reverse hN T _ ε).2])
  · exact (mapped_score ν (seedsLaw H) P A ε U true H).trans_eq (by rw [error_score,execute_risk_ennreal hN])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
