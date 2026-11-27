import MatrixGames.EquilibriumCertificates.PaidOracleProfiles
import MatrixGames.EquilibriumCertificates.PaidOracleIntegration
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Finite behavioral policies and full output laws have the same attainable charges -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
open Set Finset MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
variable {T I Q Y O : Type} [Fintype T] [Fintype I] [Fintype Q] [Fintype Y] [Nonempty O]
  [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O] [MeasurableSpace (Plan Q Y O)] [OpensMeasurableSpace (Plan Q Y O)]

omit [Fintype T] [Fintype I] [Fintype Q] [Nonempty O] [TopologicalSpace Q] [DiscreteTopology Q]
    [MeasurableSpace (Plan Q Y O)] [OpensMeasurableSpace (Plan Q Y O)] in
private theorem listClosed (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop)
    (closed : ∀ i,IsClosed {x | good i x}) (j : T⊕I) : IsClosed (listEnvironment obs good j).good := by
  cases j with
  | inl t => exact isClosed_univ
  | inr i => exact closed i

abbrev vector (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop) (U : ℝ) (k : ℕ) (μ : Measure (Plan Q Y O)) (j : T⊕I) :=
  chargeLaw (listEnvironment obs good j) U (riskIndex j) k [] Set.univ μ

omit [Nonempty O] in
set_option maxHeartbeats 900000 in
theorem collapse (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop)
    (closed : ∀ i,IsClosed {x | good i x}) {U : ℝ} (hu : 0≤U) (k : ℕ) (p : ProbabilityMeasure (Plan Q Y O)) :
    ∃ P : Policy Q Y (Stop good) (Stop good) k,∀ j,vector obs good U k p j=ENNReal.ofReal (charge (boundedExperiment obs good U) P j) := by
  classical
  let B := boundedExperiment obs good U
  let F (z : Plan Q Y O) (j : T⊕I) := deterministicCharge (listEnvironment obs good j) U (riskIndex j) z k []
  have nn (z : Plan Q Y O) j : 0≤F z j := deterministic_nonneg _ hu _ _ _ _
  have eq (z : Plan Q Y O) : F z=charge B (codeTable good z k []).policy := funext (table_charge obs good U z k [])
  have mf : Measurable F := measurable_pi_lambda _ (fun j => by
    have a := (charge_measurable (listEnvironment obs good j) (listClosed obs good closed j) hu (riskIndex j) k).ennreal_toReal
    simpa only [ENNReal.toReal_ofReal (deterministic_nonneg _ hu _ _ _ _)] using a)
  let R := ∑ v : Table (Q:=Q) (Y:=Y) good k, ‖charge B v.policy‖
  have int : Integrable F (p:Measure _) := (integrable_const R).mono' mf.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [eq]
      exact single_le_sum (fun (v : Table (Q:=Q) (Y:=Y) good k) _ => norm_nonneg (charge B v.policy)) (Finset.mem_univ (codeTable good z k [])))
  have mem : ∀ᵐ z ∂(p:Measure (Plan Q Y O)), F z∈attainable B k := Eventually.of_forall fun z => ⟨_,(eq z).symm⟩
  obtain ⟨P,hP⟩ := (attainable_convex B k).integral_mem (attainable_compact _ _).isClosed mem int
  refine ⟨P,fun j => ?_⟩
  rw [vector,charge_as_integral _ (listClosed obs good closed j) hu]
  let L : (T⊕I→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
  have coord := (L.integral_comp_comm int).trans (congrFun hP j).symm
  rw [←coord,ofReal_integral_eq_lintegral_ofReal (L.integrable_comp int) (Eventually.of_forall fun z => nn z j)]
  rfl

theorem extend (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop)
    (closed : ∀ i,IsClosed {x | good i x}) {U : ℝ} (hu : 0≤U) (k : ℕ) (P : Policy Q Y (Stop good) (Stop good) k) :
    ∃ p : ProbabilityMeasure (Plan Q Y O),∀ j,vector obs good U k p j=ENNReal.ofReal (charge (boundedExperiment obs good U) P j) := by
  classical
  let B := boundedExperiment obs good U
  obtain ⟨μ,hμ⟩ := (precommitted_plan_representation B k _).mp ⟨P,rfl⟩
  let c (v : Table (Q:=Q) (Y:=Y) good k) := ENNReal.ofReal (μ.mass v)
  let M : Measure (Plan Q Y O) := ∑ v : Table (Q:=Q) (Y:=Y) good k, c v • Measure.dirac (expandTable good v)
  have total : M Set.univ=1 := by
    simp only [M,Measure.coe_finset_sum,Finset.sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun v _ => μ.nonneg v),μ.total,ENNReal.ofReal_one]
  have nn (v : Table (Q:=Q) (Y:=Y) good k) (j : T⊕I) : 0≤charge B v.policy j := by
    have pos := deterministic_nonneg (listEnvironment obs good j) hu (riskIndex j) (expandTable good v) k []
    rw [table_charge,table_roundtrip] at pos
    exact pos
  refine ⟨⟨M,⟨total⟩⟩,fun j => ?_⟩
  rw [vector,charge_as_integral _ (listClosed obs good closed j) hu]
  change (∫⁻ z,ENNReal.ofReal (deterministicCharge _ U _ z k []) ∂M)=_
  dsimp only [M]
  rw [lintegral_finset_sum_measure,←hμ j,ENNReal.ofReal_sum_of_nonneg (fun v _ => mul_nonneg (μ.nonneg v) (nn v j))]
  apply sum_congr rfl; intro v _
  rw [lintegral_smul_measure,lintegral_dirac' _ (charge_measurable _ (listClosed obs good closed j) hu _ k),
    table_charge,table_roundtrip,ENNReal.ofReal_mul (μ.nonneg v)]
  rfl

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
