import MatrixGames.EquilibriumCertificates.LatticeOriginalTable
import MatrixGames.EquilibriumCertificates.FiniteTableStability

/-! # Transferring count and direct error budgets to the original noisy oracle -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Topology FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m H : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] [NeZero m] in
private theorem recordTime_le {Y Ω R : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (b : Slots n m H→Option Y) :
    (lastRecord P H z b).1≤H := by
  exact (terminal_time P H z (extend H b) H (bounded_terminal P H z b)).1

/-- Tests bounded by a finite positive constant are transferred with the
same multiple of total variation as the size of their range. -/
theorem testBound_bounded {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z} {d b : ℝ≥0∞}
    (test : TestBound μ ν d) (bp : b≠0) (bf : b≠⊤) {f : Z→ℝ≥0∞} (mf : Measurable f)
    (bound : ∀ x,f x≤b) : (∫⁻ x,f x ∂μ)≤(∫⁻ x,f x ∂ν)+b*d := by
  let g := fun x => f x/b
  have mg : Measurable g := mf.div_const _
  have bg (x : Z) : g x≤1 := (ENNReal.div_le_iff bp bf).mpr (by simpa using bound x)
  have eq (M : Measure Z) : (∫⁻ x,f x ∂M)=b*(∫⁻ x,g x ∂M) := by
    rw [←lintegral_const_mul' _ _ bf]
    apply lintegral_congr; intro x
    exact (by rw [mul_comm]; exact (ENNReal.div_mul_cancel bp bf).symm : f x=b*g x)
  rw [eq μ,eq ν,←mul_add]
  exact mul_le_mul_left' (test g mg bg) b

/-- One private seed implements a selected distribution of contingent
plans and the independent randomized observation channel, for every board. -/
theorem realize_lattice_plan (enc : RandomizedEncoder n m (Option ℤ)) (H : ℕ)
    (p : ProbabilityMeasure (GamePlan n m)) :
    ∃ D : Implementation n m H ℤ (GamePlan n m), D.encoder=enc ∧ D.program=planProgram H ∧
      ∀ (A : Fin n→Fin m→ℝ) (c : ℝ≥0) (E : CellLaws A c),
        MeasurePreserving (fun w => (bins D w,(D.decode (w none)).2)) (law E)
          ((Measure.pi fun t : Slots n m H => symbolLaw enc E t.2).prod (p:Measure (GamePlan n m))) := by
  letI : Nonempty (GamePlan n m) := ⟨fun _ => .inl (Classical.choice inferInstance)⟩
  letI : MetricSpace (GamePlan n m) := TopologicalSpace.metrizableSpaceMetric _
  haveI : CompactSpace (GamePlan n m) := inferInstance
  haveI : CompleteSpace (GamePlan n m) := inferInstance
  haveI : SecondCountableTopology (GamePlan n m) := inferInstance
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (GamePlan n m) := ⟨⟨inferInstance,rfl,inferInstance⟩⟩
  haveI : PolishSpace (GamePlan n m) := ⟨⟩
  haveI : BorelSpace (GamePlan n m) := gamePlanBorel
  obtain ⟨dec,dm,mp⟩ := encoder_on_original_tape enc H (p:Measure (GamePlan n m))
  exact ⟨⟨enc,dec,dm,planProgram H⟩,rfl,rfl,mp⟩

omit [NeZero n] [NeZero m] in
/-- A per-cell test-distance guarantee gives simultaneous direct-error and
count budgets under any true noise assignment. The query counter counts the
actual observed cells before an answer or a horizon deferral. -/
theorem transfer_lattice_record (enc : RandomizedEncoder n m (Option ℤ)) (H : ℕ) (hp : 0<H)
    (p : ProbabilityMeasure (GamePlan n m)) (D : Implementation n m H ℤ (GamePlan n m)) (prog : D.program=planProgram H)
    {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) (G : BinnedGame n m) (same : G.board=A)
    (ε : ℝ) {d : ℝ≥0∞} (matchLaw : ∀ q,TestBound (symbolLaw enc E q) (optionBins (G.experiment ε) q) d)
    (mp : MeasurePreserving (fun w => (bins D w,(D.decode (w none)).2)) (law E)
      ((Measure.pi fun t : Slots n m H => symbolLaw enc E t.2).prod (p:Measure (GamePlan n m)))) :
    law E (result D ⁻¹' directBad A ε) ≤ chargeLaw true (G.experiment ε) H [] Set.univ p+Fintype.card (Slots n m H)*d ∧
    (∫⁻ w,(↑(result D w).1:ℝ≥0∞) ∂law E) ≤ chargeLaw false (G.experiment ε) H [] Set.univ p+
      H*(Fintype.card (Slots n m H)*d) := by
  classical
  let realTable := Measure.pi fun t : Slots n m H => symbolLaw enc E t.2
  let designTable := arrayLaw (G.experiment ε) H
  haveI (t : Slots n m H) : IsProbabilityMeasure (optionBins (G.experiment ε) t.2) := optionProbability _ t.2
  haveI : IsProbabilityMeasure realTable := Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure designTable := Measure.pi.instIsProbabilityMeasure _
  have table : TestBound realTable designTable (Fintype.card (Slots n m H)*d) :=
    tensor_test (Slots n m H) _ _ fun t => matchLaw t.2
  have family := product_test table (show TestBound (p:Measure (GamePlan n m)) p 0 from fun _ _ _ => by simp)
  rw [add_zero] at family
  let F (err : Bool) (x : (Slots n m H→Option ℤ)×GamePlan n m) := rawPrice A ε err (lastRecord D.program H x.2 x.1)
  have meas (err : Bool) : Measurable (F err) := (rawPrice_m A ε err).comp (lastRecord_m D.program H)
  have actual (err : Bool) : (∫⁻ w,rawPrice A ε err (result D w) ∂law E) =
      ∫⁻ x,F err x ∂realTable.prod (p:Measure (GamePlan n m)) := mp.lintegral_comp (meas err)
  have design (err : Bool) : (∫⁻ x,F err x ∂designTable.prod (p:Measure (GamePlan n m))) =
      chargeLaw err (G.experiment ε) H [] Set.univ p := by
    simpa only [F,prog,←same,designTable] using direct_table_integral G ε err H p
  constructor
  · have indicator : (∫⁻ w,rawPrice A ε true (result D w) ∂law E) = law E (result D ⁻¹' directBad A ε) := by
      change (∫⁻ w,(directBad A ε).indicator (fun _ => (1:ℝ≥0∞)) (result D w) ∂law E)=_
      rw [show (fun w => (directBad A ε).indicator (fun _ => (1:ℝ≥0∞)) (result D w)) =
        (result D ⁻¹' directBad A ε).indicator (fun _ => 1) from rfl,
        lintegral_indicator (result_m D (directBad_m A ε)),lintegral_const,Measure.restrict_apply_univ,one_mul]
    rw [←indicator,actual,←design true]
    apply family _ (meas true)
    intro x; change (directBad A ε).indicator (fun _ => (1:ℝ≥0∞)) _≤1
    rw [Set.indicator_apply]; split <;> simp
  · change (∫⁻ w,rawPrice A ε false (result D w) ∂law E)≤_
    rw [actual,←design false]
    refine testBound_bounded family (by exact_mod_cast hp.ne' : (H:ℝ≥0∞)≠0) (by finiteness) (meas false) (fun x => ?_)
    change ((lastRecord D.program H x.2 x.1).1:ℝ≥0∞)≤H
    exact_mod_cast recordTime_le D.program H x.2 x.1

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
