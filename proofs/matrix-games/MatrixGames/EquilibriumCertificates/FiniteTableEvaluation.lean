import MatrixGames.EquilibriumCertificates.FeedbackTableExecution
import MatrixGames.EquilibriumCertificates.FeedbackTableCharge

/-! Finite product formulas for public-table risks and costs under random input bins. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Function Behavioral ReportLottery
open scoped BigOperators ENNReal
noncomputable section
variable {Y Ω : Type*} [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass (Option Y)]
variable [MeasurableSpace Ω] {n m N H : ℕ}

abbrev BinTable (n m H : ℕ) (Y : Type*) := Slots n m H → Option Y
def binWeight (ν : Slots n m H → Measure (Option Y)) (b : BinTable n m H Y) : ℝ :=
  ∏ i, (ν i).real {b i}
def observableRisk (T : Public (Cell n m) Y n m N H) (ν : Slots n m H → Measure (Option Y)) (p : Probe n m) (ε : ℝ) :=
  ∑ b, binWeight ν b * probability (extend H b) p ε T 0
def observableCost (T : Public (Cell n m) Y n m N H) (ν : Slots n m H → Measure (Option Y)) (ε U : ℝ) :=
  ∑ b, binWeight ν b * charge T b ε U

omit [Fintype Y] [MeasurableSingletonClass (Option Y)] in
theorem binWeight_eq (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)]
    (b : BinTable n m H Y) : (Measure.pi ν).real {b}=binWeight ν b := by
  rw [measureReal_def,←Set.univ_pi_singleton,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem binLottery (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)] :
    ∑ b, binWeight ν b=1 := by
  simp_rw [←binWeight_eq]
  simpa using sum_measureReal_singleton (μ:=Measure.pi ν) (s:=(Finset.univ : Finset (BinTable n m H Y)))

omit [Fintype Y] [MeasurableSingletonClass (Option Y)] in
private theorem test_section (P : Program n m Y Ω (Report n m)) (H : ℕ) (p : Probe n m)
    (ε : ℝ) (b : BinTable n m H Y) :
    MeasurableSet {z | test p ε (lastRecord P H z b).1 (lastRecord P H z b).2} := by
  have m := result_measurable p ε (extend H b) (asTree P H 0 (fun _ => none)) 0
  change MeasurableSet {z | test p ε (result (extend H b) z (asTree P H 0 (fun _ => none)) 0).1
    (result (extend H b) z (asTree P H 0 (fun _ => none)) 0).2} at m
  simpa only [actual_record] using m

theorem joint_risk_sum (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : ProbabilityMeasure Ω)
    (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)] (p : Probe n m) (ε : ℝ) :
    ((Measure.pi ν).prod (μ:Measure Ω)).real {w | test p ε (lastRecord P H w.2 w.1).1 (lastRecord P H w.2 w.1).2} =
      ∑ b,binWeight ν b * (μ:Measure Ω).real {z | test p ε (lastRecord P H z b).1 (lastRecord P H z b).2} := by
  let E (b : BinTable n m H Y) := {z | test p ε (lastRecord P H z b).1 (lastRecord P H z b).2}
  let C b := {b} ×ˢ E b
  have eq : {w : BinTable n m H Y × Ω | w.2∈E w.1}=⋃ b,C b := by ext w; simp [C]
  have dj : Pairwise (Function.onFun Disjoint C) := by
    intro a b neq; apply Set.disjoint_left.mpr
    intro z ha hb; exact neq ((show z.1=a from ha.1).symm.trans hb.1)
  change ((Measure.pi ν).prod (μ:Measure Ω)).real {w | w.2∈E w.1} = _
  rw [eq,measureReal_iUnion_fintype dj (fun b => (measurableSet_singleton b).prod (test_section P H p ε b))]
  simp only [C,measureReal_prod_prod,binWeight_eq,E]

theorem charged_measurable (U : ℝ) : Measurable (charged (n:=n) (m:=m) U) := by
  let f (t : ℕ×Option (Report n m)) := (t.1:ℝ) + U
  let g (t : ℕ×Option (Report n m)) (_ : Report n m) := (t.1:ℝ)
  have fm : Measurable f := by dsimp [f]; fun_prop
  have gm : Measurable (fun w : (ℕ×Option (Report n m))×Report n m => g w.1 w.2) := by dsimp [g]; fun_prop
  convert optionCases (g:=fun t : ℕ×Option (Report n m) => t.2) measurable_snd (f:=f) (l:=g) fm gm using 1
  funext s; rcases s with ⟨t,(_|x)⟩ <;> simp [charged,f,g]

omit [Fintype Y] [MeasurableSingletonClass (Option Y)] in
theorem charged_integrable (P : Program n m Y Ω (Report n m)) (H : ℕ)
    (η : Measure (BinTable n m H Y × Ω)) [IsFiniteMeasure η] (U : ℝ) :
    Integrable (fun w => charged U (lastRecord P H w.2 w.1)) η := by
  apply (integrable_const ((H:ℝ)+|U|)).mono' ((charged_measurable U).comp (lastRecord_m P H)).aestronglyMeasurable
  apply Filter.Eventually.of_forall; intro ⟨b,z⟩
  let r := lastRecord P H z b
  have bound : r.1≤H := (terminal_time P H z (extend H b) H (u:=r.1) (x:=r.2) (bounded_terminal P H z b)).1
  change |(r.1:ℝ) + (if r.2.isSome then 0 else U)| ≤ _
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add (by exact_mod_cast bound) (by split <;> simp)

theorem joint_charge_sum (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : ProbabilityMeasure Ω)
    (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)] (U : ℝ) :
    (∫ w,charged U (lastRecord P H w.2 w.1) ∂(Measure.pi ν).prod (μ:Measure Ω)) =
      ∑ b,binWeight ν b * ∫ z, charged U (lastRecord P H z b) ∂(μ:Measure Ω) := by
  rw [integral_prod _ (charged_integrable P H _ U),integral_fintype _ Integrable.of_finite]
  simp only [smul_eq_mul,binWeight_eq]

/-- A single public table simultaneously approximates all real-board direct-error
probabilities for all independent symbol laws, at unchanged expected charge. -/
theorem finite_table_forward (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : ProbabilityMeasure Ω)
    {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) :
    ∃ T : Public (Cell n m) Y n m N H, ∀ (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)],
      (∀ p : Probe n m, |observableRisk T ν p ε - ((Measure.pi ν).prod (μ:Measure Ω)).real
        {w | test p ε (lastRecord P H w.2 w.1).1 (lastRecord P H w.2 w.1).2}| ≤ budget p γ) ∧
      (∀ U : ℝ,observableCost T ν ε U = ∫ w,charged U (lastRecord P H w.2 w.1) ∂(Measure.pi ν).prod (μ:Measure Ω)) := by
  classical
  obtain ⟨T,good⟩ := public_tree_error_and_cost P H μ he hg hN
  refine ⟨T,fun ν _ => ⟨fun p => ?_,fun U => ?_⟩⟩
  · rw [observableRisk,joint_risk_sum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ b, binWeight ν b * budget p γ := sum_le_sum (fun b _ => by
        rw [←mul_sub,abs_mul,abs_of_nonneg (by exact prod_nonneg fun _ _ => measureReal_nonneg : 0 ≤ binWeight ν b)]
        exact mul_le_mul_of_nonneg_left ((good b).1 p) (prod_nonneg fun _ _ => measureReal_nonneg))
      _ = _ := by rw [←sum_mul,binLottery,one_mul]
  · simp only [observableCost,joint_charge_sum,(good _).2 U]

/-- Every finite table has an actual measurable private implementation with
the exact finite polynomial mixture for all symbol laws and all choices of costs. -/
theorem finite_table_reverse [MeasurableSingletonClass Y] (hN : 0<N)
    (T : Public (Cell n m) Y n m N H) (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)]
    (ε : ℝ) :
    (∀ p : Probe n m, observableRisk T ν p ε = ((Measure.pi ν).prod (seedsLaw H)).real
       {w | test p ε (lastRecord (execute hN T) H w.2 w.1).1 (lastRecord (execute hN T) H w.2 w.1).2}) ∧
    (∀ U : ℝ, observableCost T ν ε U =
       ∫ w,charged U (lastRecord (execute hN T) H w.2 w.1) ∂(Measure.pi ν).prod (seedsLaw H)) := by
  let μ : ProbabilityMeasure (seeds H) := ⟨seedsLaw H,inferInstance⟩
  constructor
  · intro p
    change observableRisk T ν p ε = ((Measure.pi ν).prod (μ:Measure (seeds H))).real _
    rw [joint_risk_sum (execute hN T) H μ ν p ε]
    simp only [observableRisk,μ,ProbabilityMeasure.coe_mk,execute_probability]
  · intro U
    change observableCost T ν ε U = ∫ w, _ ∂(Measure.pi ν).prod (μ:Measure (seeds H))
    rw [joint_charge_sum (execute hN T) H μ ν U,observableCost]
    apply sum_congr rfl; intro b _
    rw [charge_of_metadata (execute hN T) H μ T b ε U
      (fun v => (execute_probability hN T b (.metadata v) ε).symm)]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
