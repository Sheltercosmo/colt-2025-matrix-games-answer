import MatrixGames.EquilibriumCertificates.FiniteBehavioralTrees
import MatrixGames.EquilibriumCertificates.FiniteAnswerLottery

/-! A measurable draw from any finite real-valued behavioral lottery with its exact mass law. -/
namespace GameUniqueness.EquilibriumCertificates.Behavioral
open MeasureTheory Set Finset ProbabilityTheory AdaptiveExperiment FiniteExperiment
open scoped ENNReal BigOperators
noncomputable section
variable {I Q : Type*} [Fintype I] [Fintype Q] {n m N : ℕ}

theorem sample_lottery [Nonempty I] (L : Lottery I) :
    ∃ f : ℝ→I, (∀ i, MeasurableSet {u | f u=i}) ∧ ∀ i, seedLaw.real {u | f u=i}=L.mass i := by
  classical
  let e := Fintype.equivFin I
  letI : Nonempty (Fin (Fintype.card I)) := e.nonempty_congr.mp inferInstance
  let w (i : Fin (Fintype.card I)) := ENNReal.ofReal (L.mass (e.symm i))
  have ht : ∑ i, w i=1 := by
    rw [←e.sum_comp]
    simp only [w,Equiv.symm_apply_apply,←ENNReal.ofReal_sum_of_nonneg (fun _ _ => L.nonneg _),L.total,ENNReal.ofReal_one]
  let M := PMF.ofFintype w ht
  obtain ⟨f,fm,eq⟩ := private_uniform_simulates M.toMeasure
  refine ⟨fun u => e.symm (f u),?_,?_⟩
  · intro i; simp only [Equiv.symm_apply_eq]
    exact fm (measurableSet_singleton _)
  · intro i
    have m := fm (measurableSet_singleton (e i))
    have h := congrArg (fun ν : Measure _ => ν {e i}) eq
    simp only [Measure.map_apply fm (measurableSet_singleton _),PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
    simp only [Equiv.symm_apply_eq,measureReal_def]
    apply (congrArg ENNReal.toReal h).trans
    change (ENNReal.ofReal (L.mass (e.symm (e i)))).toReal = _
    rw [Equiv.symm_apply_apply,ENNReal.toReal_ofReal (L.nonneg _)]

def taggedLottery (c : PublicNode Q n m N) (hN : 0<N) : Lottery (Kind Q × Fin N) where
  mass a := c.lottery.mass a.1/N
  nonneg _ := div_nonneg (c.lottery.nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hz : (N:ℝ)≠0 := by positivity
    simpa only [show ∀ a : ℝ, (N:ℝ)*(a/N)=a by intro a; field_simp] using c.lottery.total

def sampled (c : PublicNode Q n m N) (hN : 0<N) : ℝ→Kind Q × Fin N := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact (sample_lottery (taggedLottery c hN)).choose

theorem sampled_fiber (c : PublicNode Q n m N) (hN : 0<N) (a : Kind Q × Fin N) :
    MeasurableSet {u | sampled c hN u=a} ∧ seedLaw.real {u | sampled c hN u=a} = c.lottery.mass a.1/N := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact ⟨(sample_lottery (taggedLottery c hN)).choose_spec.1 a,(sample_lottery (taggedLottery c hN)).choose_spec.2 a⟩

/-- A single draw at the current node and any independent tail seed. -/
theorem fiber_product {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (f : ℝ→I) (fm : ∀ i, MeasurableSet {u | f u=i}) (U : I→Set Z) (um : ∀ i,MeasurableSet (U i)) :
    (ν.prod seedLaw).real {z | z.1∈U (f z.2)} = ∑ i, seedLaw.real {u | f u=i}*ν.real (U i) := by
  classical
  let C i := (U i) ×ˢ {u : ℝ | f u=i}
  have eq : {z : Z×ℝ | z.1∈U (f z.2)}=⋃ i,C i := by
    ext z; simp [C,Set.mem_prod]
  have dj : Pairwise (Function.onFun Disjoint C) := by
    intro i j ne; apply Set.disjoint_left.mpr
    intro z a b; exact ne (a.2.symm.trans b.2)
  rw [eq,measureReal_iUnion_fintype dj (fun i => (um i).prod (fm i))]
  apply sum_congr rfl; intro i _
  simp [C,measureReal_def,Measure.prod_prod,mul_comm]

end
end GameUniqueness.EquilibriumCertificates.Behavioral
