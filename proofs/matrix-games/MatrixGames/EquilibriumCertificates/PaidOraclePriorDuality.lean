import MatrixGames.EquilibriumCertificates.PaidOracleFiniteEquivalence

/-! # The pointwise paid-oracle optimum is the supremum of finite-prior Bellman prices -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
open Set Finset MeasureTheory TopologicalSpace
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {T Θ Q Y O : Type} [Fintype T] [Fintype Q] [Fintype Y] [Nonempty O]
 [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O] [MeasurableSpace (Plan Q Y O)]
 [T2Space (Plan Q Y O)] [PseudoMetrizableSpace (Plan Q Y O)] [CompactSpace (Plan Q Y O)] [BorelSpace (Plan Q Y O)]

def feasible (target : T→Q→Lottery (Option Y)) (alt : Θ→Q→Lottery (Option Y)) (good : Θ→O→Prop)
    (U : ℝ) (H : ℕ) (r α : ℝ) : Prop :=
  ∃ p : ProbabilityMeasure (Plan Q Y O),
    (∀ t,chargeLaw (O:=O) ⟨target t,Set.univ⟩ U false H [] Set.univ p≤ENNReal.ofReal r) ∧
    ∀ i,chargeLaw ⟨alt i,{o | good i o}⟩ U true H [] Set.univ p≤ENNReal.ofReal α

structure Prices (T Θ : Type) [Fintype T] (U α : ℝ) where
  alternatives : Finset Θ
  cost : T→ℝ
  risk : alternatives→ℝ
  cost_nonneg : ∀ t,0≤cost t
  total : ∑ t,cost t=1
  risk_nonneg : ∀ i,0≤risk i
  cap : ∑ i,risk i≤U/α

def price (target : T→Q→Lottery (Option Y)) (alt : Θ→Q→Lottery (Option Y)) (good : Θ→O→Prop)
    (U : ℝ) (H : ℕ) (α : ℝ) (w : Prices T Θ U α) : ℝ :=
  boundedPriorValue (Sum.elim target (fun i : w.alternatives => alt i.val)) (fun i : w.alternatives => good i.val)
    U H w.cost w.risk - α*(∑ i,w.risk i)

theorem finite_prior_feasibility (target : T→Q→Lottery (Option Y)) (alt : Θ→Q→Lottery (Option Y)) (good : Θ→O→Prop)
    (closed : ∀ i,IsClosed {o | good i o}) {U α r : ℝ} (hu : 0≤U) (ha : 0<α) (hr : 0≤r) (H : ℕ) :
    feasible target alt good U H r α ↔ ∀ w : Prices T Θ U α,price target alt good U H α w≤r := by
  classical
  let O' (D : Finset Θ) := Sum.elim target (fun i : D => alt i.val)
  let G (D : Finset Θ) := fun i : D => good i.val
  constructor
  · rintro ⟨p,cost,valid⟩ w
    let D := w.alternatives
    obtain ⟨P,same⟩ := collapse (O' D) (G D) (fun i => closed i.val) hu H p
    have f : ∃ P : Policy Q Y (Stop (G D)) (Stop (G D)) H,
        (∀ t,charge (boundedExperiment (O' D) (G D) U) P (.inl t)≤r) ∧
          ∀ i,charge (boundedExperiment (O' D) (G D) U) P (.inr i)≤α := by
      refine ⟨P,fun t => (ENNReal.ofReal_le_ofReal_iff hr).mp ?_,fun i => (ENNReal.ofReal_le_ofReal_iff ha.le).mp ?_⟩
      · exact (same (.inl t)).ge.trans (cost t)
      · exact (same (.inr i)).ge.trans (valid i.val)
    exact sub_le_iff_le_add.mpr ((bounded_prior_duality _ _ U H hr ha).mp f w.cost w.risk w.cost_nonneg w.total w.risk_nonneg w.cap)
  · intro prior
    let E := listEnvironment (Sum.elim target alt) good
    let b : T⊕Θ→ℝ≥0∞ := Sum.elim (fun _ => ENNReal.ofReal r) (fun _ => ENNReal.ofReal α)
    have ec : ∀ j,IsClosed (E j).good := by rintro (t|i);exact isClosed_univ;exact closed i
    suffices ∃ p : ProbabilityMeasure (Plan Q Y O),∀ j,chargeLaw (E j) U (riskIndex j) H [] Set.univ p≤b j by
      obtain ⟨p,charge⟩ := this
      exact ⟨p,fun t => charge (.inl t),fun i => charge (.inr i)⟩
    apply (finite_subfamilies E ec U H riskIndex b).mpr
    intro F
    let D := F.toRight
    obtain ⟨P,cost,err⟩ := (bounded_prior_duality (O' D) (G D) U H hr ha).mpr (fun π e πn total en cap =>
      sub_le_iff_le_add.mp (prior ⟨D,π,e,πn,total,en,cap⟩))
    obtain ⟨p,charge⟩ := extend (O' D) (G D) (fun i => closed i.val) hu H P
    refine ⟨p,?_⟩
    rintro (t|i) mem
    · exact (charge (.inl t)).le.trans (ENNReal.ofReal_le_ofReal (cost t))
    · let j : D := ⟨i,Finset.mem_toRight.mpr mem⟩
      exact (charge (.inr j)).le.trans (ENNReal.ofReal_le_ofReal (err j))

def optimal (target : T→Q→Lottery (Option Y)) (alt : Θ→Q→Lottery (Option Y)) (good : Θ→O→Prop)
    (U : ℝ) (H : ℕ) (α : ℝ) : ℝ≥0∞ :=
  sInf {z | ∃ r : ℝ,0≤r ∧ feasible target alt good U H r α ∧ z=ENNReal.ofReal r}

/-- The alternatives range over an arbitrary parameter space. At each finite
list the prior pays for actual queries and overflow fallback on all target
noise laws, and prices direct mistakes at a total error weight of at most U/α. -/
theorem finite_prior_value (target : T→Q→Lottery (Option Y)) (alt : Θ→Q→Lottery (Option Y)) (good : Θ→O→Prop)
    (closed : ∀ i,IsClosed {o | good i o}) {U α : ℝ} (hu : 0≤U) (ha : 0<α) (H : ℕ) :
    optimal target alt good U H α = ⨆ w : Prices T Θ U α,ENNReal.ofReal (price target alt good U H α w) := by
  let d := ⨆ w : Prices T Θ U α,ENNReal.ofReal (price target alt good U H α w)
  apply le_antisymm
  · by_cases inf : d=⊤
    · exact le_top.trans_eq inf.symm
    · have fin := ENNReal.ofReal_toReal inf
      apply le_trans (sInf_le (a:=ENNReal.ofReal d.toReal) ?_) fin.le
      refine ⟨d.toReal,ENNReal.toReal_nonneg,(finite_prior_feasibility target alt good closed hu ha ENNReal.toReal_nonneg H).mpr (fun w => ?_),rfl⟩
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        ((le_iSup (fun w : Prices T Θ U α => ENNReal.ofReal (price target alt good U H α w)) w).trans_eq fin.symm)
  · apply le_sInf; rintro z ⟨r,hr,f,rfl⟩
    exact iSup_le fun w => ENNReal.ofReal_le_ofReal ((finite_prior_feasibility target alt good closed hu ha hr H).mp f w)

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
