import MatrixGames.EquilibriumCertificates.CountableObservationPolicies
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Averaging the exact costs of contingent lattice plans -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Q Y O Ω : Type*} [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O]
  [MeasurableSpace (Plan Q Y O)] [OpensMeasurableSpace (Plan Q Y O)] [MeasurableSpace Ω]

theorem chargeLaw_measurable (err : Bool) (E : Environment Q Y O) (closed : IsClosed E.good)
    (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S)
    (K : Ω→Measure (Plan Q Y O)) (mk : Measurable K) :
    Measurable fun x => chargeLaw err E k h S (K x) := by
  induction k generalizing h S with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [chargeLaw]
    apply Measurable.add
    · cases err
      · exact measurable_const
      · exact (Measure.measurable_coe (ms.inter (invalid_open h E closed).measurableSet)).comp mk
    · apply Finset.measurable_sum; intro q _
      have mq := ms.inter (query_open (O:=O) h q).measurableSet
      apply Measurable.add
      · cases err
        · exact (Measure.measurable_coe mq).comp mk
        · exact measurable_const
      · apply Finset.measurable_sum; intro y _
        exact measurable_const.mul (ih _ _ mq)

/-- Sampling a random contingent plan before an experiment integrates its
deterministic charges against the private law of that plan. This also
covers private kernels which randomize again after the initial seed. -/
theorem chargeLaw_bind (err : Bool) (E : Environment Q Y O) (closed : IsClosed E.good)
    (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S)
    (μ : Measure Ω) (K : Ω→Measure (Plan Q Y O)) (mk : Measurable K) :
    chargeLaw err E k h S (μ.bind K) = ∫⁻ x,chargeLaw err E k h S (K x) ∂μ := by
  induction k generalizing h S with
  | zero => simp [chargeLaw]
  | succ k ih =>
    have mi := ms.inter (invalid_open h E closed).measurableSet
    have mq (q : Q) := ms.inter (query_open (O:=O) h q).measurableSet
    have mm (q : Q) (y : Y) := chargeLaw_measurable err E closed k (h++[(q,y)]) _ (mq q) K mk
    let term (q : Q) (x : Ω) := (if err then 0 else K x (S∩queryEvent h q))+
      ∑ y∈E.bins q,(E.prob q y:ℝ≥0∞)*chargeLaw err E k (h++[(q,y)]) (S∩queryEvent h q) (K x)
    have mhead (q : Q) : Measurable (fun x => if err then (0:ℝ≥0∞) else K x (S∩queryEvent h q)) := by
      cases err
      · exact (Measure.measurable_coe (mq q)).comp mk
      · exact measurable_const
    have mt (q : Q) : Measurable (term q) := (mhead q).add
      (Finset.measurable_sum _ fun y _ => measurable_const.mul (mm q y))
    have mr : Measurable fun x => if err then K x (S∩invalidEvent h E) else 0 := by
      cases err
      · exact measurable_const
      · exact (Measure.measurable_coe mi).comp mk
    simp only [chargeLaw]
    rw [lintegral_add_left mr _,lintegral_finset_sum _ (fun q _ => mt q)]
    congr 1
    · cases err <;> simp [Measure.bind_apply mi mk.aemeasurable]
    · apply sum_congr rfl; intro q _
      rw [lintegral_add_left (mhead q) _,lintegral_finset_sum _ (fun y _ => measurable_const.mul (mm q y))]
      congr 1
      · cases err <;> simp [Measure.bind_apply (mq q) mk.aemeasurable]
      · apply sum_congr rfl; intro y _
        rw [ih _ _ (mq q),lintegral_const_mul' _ _ ENNReal.coe_ne_top]

theorem chargeLaw_integral (err : Bool) (E : Environment Q Y O) (closed : IsClosed E.good)
    (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S)
    (μ : Measure (Plan Q Y O)) :
    chargeLaw err E k h S μ = ∫⁻ p,chargeLaw err E k h S (Measure.dirac p) ∂μ := by
  simpa only [Measure.bind_dirac] using chargeLaw_bind err E closed k h S ms μ Measure.dirac Measure.measurable_dirac

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
