import MatrixGames.EquilibriumCertificates.LatticeContingencyTables
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exact finite reduction of a lattice learner with arbitrary reports -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
open Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {I Q Y O : Type} [Fintype I] [Fintype Q] [DecidableEq Y] [Nonempty O]
  [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O]
  [MeasurableSpace (Plan Q Y O)] [OpensMeasurableSpace (Plan Q Y O)]

def riskVector (E : I→Environment Q Y O) (k : ℕ) (μ : Measure (Plan Q Y O)) : I⊕I→ℝ≥0∞ :=
  Sum.elim (fun i => chargeLaw false (E i) k [] Set.univ μ) (fun i => chargeLaw true (E i) k [] Set.univ μ)

omit [Nonempty O] in
private theorem dirac_vector (E : I→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (k : ℕ) (p : Plan Q Y O) (j : I⊕I) :
    riskVector E k (Measure.dirac p) j=ENNReal.ofReal (charge (localExperiment E) (codeTable E p k []).policy j) := by
  cases j with
  | inl i =>
    rw [riskVector,Sum.elim_inl,dirac_charge false _ (closed i) _ _ _ _ MeasurableSet.univ,if_pos (Set.mem_univ p)]
    exact table_charge E p false k [] i
  | inr i =>
    rw [riskVector,Sum.elim_inr,dirac_charge true _ (closed i) _ _ _ _ MeasurableSet.univ,if_pos (Set.mem_univ p)]
    exact table_charge E p true k [] i

omit [Fintype I] [DecidableEq Y] [Nonempty O] in
private theorem entry_measurable (E : I→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (k : ℕ) (j : I⊕I) : Measurable fun p => riskVector E k (Measure.dirac p) j := by
  cases j with
  | inl i => exact chargeLaw_measurable false _ (closed i) _ _ _ MeasurableSet.univ _ Measure.measurable_dirac
  | inr i => exact chargeLaw_measurable true _ (closed i) _ _ _ MeasurableSet.univ _ Measure.measurable_dirac

omit [Fintype I] [DecidableEq Y] [Nonempty O] in
private theorem vector_average (E : I→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (k : ℕ) (μ : Measure (Plan Q Y O)) (j : I⊕I) :
    riskVector E k μ j=∫⁻ p,riskVector E k (Measure.dirac p) j ∂μ := by
  cases j with
  | inl i => exact chargeLaw_integral false _ (closed i) _ _ _ MeasurableSet.univ μ
  | inr i => exact chargeLaw_integral true _ (closed i) _ _ _ MeasurableSet.univ μ

omit [Nonempty O] in
set_option maxHeartbeats 1300000 in
/-- Every private law over genuine report-valued public-history plans has
one finite behavioral policy with exactly its costs and errors on the list. -/
theorem collapse_lattice_law (E : I→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (k : ℕ) (p : ProbabilityMeasure (Plan Q Y O)) :
    ∃ P : Policy Q (commonBins E) (Profile (accepts E)) Unit k,
      ∀ j,riskVector E k p j=ENNReal.ofReal (charge (localExperiment E) P j) := by
  classical
  let f (z : Plan Q Y O) (j : I⊕I) := (riskVector E k (Measure.dirac z) j).toReal
  have eq (z : Plan Q Y O) : f z=charge (localExperiment E) (codeTable E z k []).policy := by
    funext j
    exact (congrArg ENNReal.toReal (dirac_vector E closed k z j)).trans
      (ENNReal.toReal_ofReal (code_charge_nonneg E _ _ j))
  have mf : Measurable f := measurable_pi_lambda _ (fun j => (entry_measurable E closed k j).ennreal_toReal)
  let R := ∑ v : Table E k, ‖charge (localExperiment E) v.policy‖
  have int : Integrable f (p:Measure (Plan Q Y O)) := (integrable_const R).mono' mf.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [eq]
      exact single_le_sum (fun (v : Table E k) _ => norm_nonneg (charge (localExperiment E) v.policy))
        (Finset.mem_univ (codeTable E z k [])))
  have mem : ∀ᵐ z ∂(p:Measure (Plan Q Y O)), f z∈attainable (localExperiment E) k :=
    Eventually.of_forall fun z => ⟨_,(eq z).symm⟩
  obtain ⟨P,hP⟩ := (attainable_convex (localExperiment E) k).integral_mem (attainable_compact _ _).isClosed mem int
  refine ⟨P,fun j => ?_⟩
  rw [vector_average E closed]
  let L : (I⊕I→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
  have coord := (L.integral_comp_comm int).trans (congrFun hP j).symm
  rw [←coord,ofReal_integral_eq_lintegral_ofReal (L.integrable_comp int)
    (Eventually.of_forall fun z => ENNReal.toReal_nonneg)]
  apply lintegral_congr; intro z
  rw [dirac_vector E closed]
  change ENNReal.ofReal _=ENNReal.ofReal (f z j)
  rw [eq]

/-- Conversely, a finite behavioral policy extends to a private law on all
real reports and public bins, while keeping every charge in the list. -/
theorem extend_lattice_law (E : I→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (k : ℕ) (P : Policy Q (commonBins E) (Profile (accepts E)) Unit k) :
    ∃ p : ProbabilityMeasure (Plan Q Y O), ∀ j,riskVector E k p j=ENNReal.ofReal (charge (localExperiment E) P j) := by
  classical
  obtain ⟨μ,hμ⟩ := (precommitted_plan_representation (localExperiment E) k _).mp ⟨P,rfl⟩
  let c (v : Table E k) := ENNReal.ofReal (μ.mass v)
  let M : Measure (Plan Q Y O) := ∑ v : Table E k, c v • Measure.dirac (expandTable E v)
  have total : M Set.univ=1 := by
    simp only [M,Measure.coe_finset_sum,Finset.sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun v _ => μ.nonneg v),μ.total,ENNReal.ofReal_one]
  refine ⟨⟨M,⟨total⟩⟩,fun j => ?_⟩
  rw [vector_average E closed]
  change (∫⁻ z,riskVector E k (Measure.dirac z) j ∂M)=_
  dsimp only [M]
  rw [lintegral_finset_sum_measure,←hμ j,ENNReal.ofReal_sum_of_nonneg
    (fun v _ => mul_nonneg (μ.nonneg v) (code_charge_nonneg E _ v j))]
  apply sum_congr rfl; intro v _
  rw [lintegral_smul_measure,lintegral_dirac' _ (entry_measurable E closed k j),dirac_vector E closed,
    table_roundtrip,ENNReal.ofReal_mul (μ.nonneg v)]
  rfl

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
