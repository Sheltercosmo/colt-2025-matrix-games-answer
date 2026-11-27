import MatrixGames.EquilibriumCertificates.PaidOraclePlans

/-! # Integrating the deterministic charges of an unknown-board contingent plan -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
open MeasureTheory Set Finset
open scoped ENNReal NNReal BigOperators
noncomputable section

private structure Integrated {Z : Type*} [MeasurableSpace Z] (F : Measure Z→ℝ≥0∞) : Prop where
  meas : Measurable fun z => F (Measure.dirac z)
  average : ∀ μ : Measure Z, F μ=∫⁻ z,F (Measure.dirac z) ∂μ

variable {Z : Type*} [MeasurableSpace Z] {f g : Measure Z→ℝ≥0∞}

private theorem mass {S : Set Z} (ms : MeasurableSet S) : Integrated fun μ : Measure Z => μ S := by
  refine ⟨?_,fun μ => ?_⟩
  · simpa only [Measure.dirac_apply' _ ms] using (measurable_const.indicator ms : Measurable (S.indicator fun _ => (1:ℝ≥0∞)))
  · simp [Measure.dirac_apply' _ ms,lintegral_indicator ms,Pi.one_def]

private theorem scale (a : ℝ≥0∞) (af : a≠⊤) (h : Integrated f) : Integrated fun μ => a*f μ := by
  refine ⟨measurable_const.mul h.meas,?_⟩;intro μ
  rw [lintegral_const_mul' _ _ af,h.average μ]

private theorem plus (hf : Integrated f) (hg : Integrated g) : Integrated fun μ => f μ+g μ := by
  refine ⟨hf.meas.add hg.meas,?_⟩; intro μ
  rw [lintegral_add_left hf.meas _,hf.average μ,hg.average μ]

private theorem finite_sum {I : Type*} [Fintype I] {F : I→Measure Z→ℝ≥0∞}
    (h : ∀ i,Integrated (F i)) : Integrated fun μ => ∑ i,F i μ := by
  refine ⟨Finset.measurable_sum _ (fun i _ => (h i).meas),?_⟩; intro μ
  rw [lintegral_finset_sum _ fun i _ => (h i).meas]
  exact Finset.sum_congr rfl (fun i _ => (h i).average μ)

variable {Q Y O : Type*} [Fintype Q] [Fintype Y] [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O]
  [MeasurableSpace (Plan Q Y O)] [OpensMeasurableSpace (Plan Q Y O)]

private theorem paid_integrated (E : Environment Q Y O) (closed : IsClosed E.good) (U : ℝ) (err : Bool)
    (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S) :
    Integrated (chargeLaw E U err k h S) := by
  have stop (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S) :
      Integrated (stopMass err U E.good h S) := by
    cases err
    · exact scale _ ENNReal.ofReal_ne_top (mass (ms.inter (defer_open h).measurableSet))
    · exact mass (ms.inter (bad_open h closed).measurableSet)
  have fee (x : ℝ) : (if err then 0 else ENNReal.ofReal x)≠⊤ := by cases err <;> simp
  induction k generalizing h S with
  | zero => exact plus (stop h S ms) (finite_sum fun q => scale _ (fee U) (mass (ms.inter (choosing_open h q).measurableSet)))
  | succ k ih =>
    apply plus (stop h S ms);apply finite_sum;intro q
    have mq := ms.inter (choosing_open (O:=O) h q).measurableSet
    apply plus (scale _ (fee _) (mass mq))
    exact finite_sum fun y => scale _ ENNReal.ofReal_ne_top (ih (h++[(q,y)]) _ mq)

open Classical in
theorem dirac_charge (E : Environment Q Y O) (closed : IsClosed E.good) {U : ℝ} (hu : 0≤U)
    (err : Bool) (p : Plan Q Y O) (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S) :
    chargeLaw E U err k h S (Measure.dirac p) =
      if p∈S then ENNReal.ofReal (deterministicCharge E U err p k h) else 0 := by
  classical
  have point (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S) :
      stopMass err U E.good h S (Measure.dirac p) =
        (if p∈S then (p h).elim (fun z => ENNReal.ofReal (stopValue U err E.good z)) (fun _ => 0) else 0) := by
    have mb := ms.inter (bad_open h closed).measurableSet
    have md := ms.inter (defer_open h).measurableSet
    unfold stopMass
    simp only [Measure.dirac_apply' _ mb,Measure.dirac_apply' _ md,Set.indicator_apply,Pi.one_apply]
    cases act : p h with
    | inl z =>
      cases z with
      | inl u => cases err <;> by_cases hs : p∈S <;> simp [stopMass,stopValue,Measure.dirac_apply' _ mb,Measure.dirac_apply' _ md,indicator_apply,deferEvent,badEvent,hs,act]
      | inr x => cases err <;> by_cases hs : p∈S <;> by_cases gx : x∈E.good <;> simp [stopMass,stopValue,Measure.dirac_apply' _ mb,Measure.dirac_apply' _ md,indicator_apply,deferEvent,badEvent,hs,act,gx]
    | inr q => cases err <;> by_cases hs : p∈S <;> simp [stopMass,Measure.dirac_apply' _ mb,Measure.dirac_apply' _ md,indicator_apply,deferEvent,badEvent,hs,act]
  have head (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S) (q : Q) :
      Measure.dirac p (S∩choosing h q) = if p∈S ∧ p h=.inr q then 1 else 0 := by
    rw [Measure.dirac_apply' _ (ms.inter (choosing_open h q).measurableSet),indicator_apply]
    simp [choosing]
  induction k generalizing h S with
  | zero =>
    simp only [chargeLaw,point _ _ ms,head _ _ ms]
    rcases act : p h with z|q <;> by_cases hs : p∈S <;> cases err <;>
      simp [deterministicCharge,finalChoice,act,hs,stopValue,mul_ite,ite_mul]
  | succ k ih =>
    simp only [chargeLaw,point _ _ ms,head _ _ ms]
    simp_rw [ih _ _ (ms.inter (choosing_open _ _).measurableSet)]
    by_cases hs : p∈S
    · rcases act : p h with z|q
      · simp [hs,choosing,act,deterministicCharge]
      · have nn (a : Q) := add_nonneg zero_le_one (mul_nonneg hu ((E.obs a).nonneg none))
        have rest (a : Q) : 0≤∑ y,(E.obs a).mass (some y)*deterministicCharge E U err p k (h++[(a,y)]) :=
          sum_nonneg fun y _ => mul_nonneg ((E.obs a).nonneg _) (deterministic_nonneg E hu err p k _)
        simp only [hs,if_true,act,Sum.elim_inr,zero_add,choosing,Set.mem_inter_iff,true_and,Set.mem_preimage,
          Set.image_singleton,Set.mem_singleton_iff,Sum.inr.injEq,deterministicCharge]
        rw [Finset.sum_eq_single q]
        · cases err <;> simp [Finset.sum_ite_eq',Finset.sum_ite_eq,
          ENNReal.ofReal_add (nn q),ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg ((E.obs q).nonneg _) (deterministic_nonneg E hu _ p k _)),
          ENNReal.ofReal_mul ((E.obs q).nonneg _),rest]
        · intro b _ ne; simp [ne,Ne.symm ne]
        · simp
    · simp [hs]

theorem charge_as_integral (E : Environment Q Y O) (closed : IsClosed E.good) {U : ℝ} (hu : 0≤U)
    (err : Bool) (k : ℕ) (p : Measure (Plan Q Y O)) :
    chargeLaw E U err k [] Set.univ p=∫⁻ z,ENNReal.ofReal (deterministicCharge E U err z k []) ∂p := by
  rw [(paid_integrated E closed U err k [] Set.univ MeasurableSet.univ).average]
  apply lintegral_congr;intro z
  simp [dirac_charge E closed hu err z k [] Set.univ MeasurableSet.univ]

theorem charge_measurable (E : Environment Q Y O) (closed : IsClosed E.good) {U : ℝ} (hu : 0≤U)
    (err : Bool) (k : ℕ) : Measurable fun p => ENNReal.ofReal (deterministicCharge E U err p k []) := by
  simpa only [dirac_charge E closed hu err _ k [] Set.univ MeasurableSet.univ,Set.mem_univ,if_true] using
    (paid_integrated E closed U err k [] Set.univ MeasurableSet.univ).meas

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
