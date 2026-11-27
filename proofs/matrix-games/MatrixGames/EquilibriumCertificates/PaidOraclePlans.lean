import MatrixGames.EquilibriumCertificates.PointwisePriorRecursion
import MatrixGames.EquilibriumCertificates.FiniteHistoryCompactness
import MatrixGames.EquilibriumCertificates.PrecommittedExperimentPlans
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Plans with mandatory payment for overflow and voluntary deferral -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
open MeasureTheory Set Finset Topology TopologicalSpace
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {Q Y O : Type*} [Fintype Q] [Fintype Y]

abbrev Plan (Q Y O : Type*) := FiniteExperiment.Plan Q Y (Unit⊕O)

structure Environment (Q Y O : Type*) [Fintype Y] where
  obs : Q→Lottery (Option Y)
  good : Set O

def stopValue (U : ℝ) (err : Bool) (good : Set O) : Unit⊕O→ℝ
  | .inl _ => if err then 0 else U
  | .inr x => by classical exact if err && decide (x∉good) then 1 else 0

def finalChoice (a : (Unit⊕O)⊕Q) : Unit⊕O := a.elim id (fun _ => .inl ())

def deterministicCharge (E : Environment Q Y O) (U : ℝ) (err : Bool) (p : Plan Q Y O) :
    ℕ→PublicHistory Q Y→ℝ
  | 0,h => stopValue U err E.good (finalChoice (p h))
  | k+1,h => (p h).elim (stopValue U err E.good) (fun q =>
      (if err then 0 else 1+U*(E.obs q).mass none)+
        ∑ y,(E.obs q).mass (some y)*deterministicCharge E U err p k (h++[(q,y)]))

omit [Fintype Q] in
theorem deterministic_nonneg (E : Environment Q Y O) {U : ℝ} (hu : 0≤U) (err : Bool)
    (p : Plan Q Y O) (k : ℕ) (h : PublicHistory Q Y) : 0≤deterministicCharge E U err p k h := by
  have pos (v : Unit⊕O) : 0≤stopValue U err E.good v := by
    cases v <;> cases err <;> simp [stopValue,hu]
    split <;> norm_num
  induction k generalizing h with
  | zero => exact pos _
  | succ k ih =>
    rw [deterministicCharge]
    cases p h with
    | inl x => exact pos x
    | inr q =>
      refine add_nonneg ?_ (sum_nonneg fun y _ => mul_nonneg ((E.obs q).nonneg _) (ih _))
      split <;> first | exact le_rfl | exact add_nonneg zero_le_one (mul_nonneg hu ((E.obs q).nonneg _))

variable [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O]
def choosing (h : PublicHistory Q Y) (a : Q) : Set (Plan Q Y O) := (fun p => p h) ⁻¹' (Sum.inr '' {a})
def deferEvent (h : PublicHistory Q Y) : Set (Plan Q Y O) := (fun p => p h) ⁻¹' (Sum.inl '' (Sum.inl '' Set.univ))
def badEvent (h : PublicHistory Q Y) (G : Set O) : Set (Plan Q Y O) :=
  (fun p => p h) ⁻¹' (Sum.inl '' (Sum.inr '' Gᶜ))

omit [Fintype Q] [Fintype Y] in
theorem choosing_open (h : PublicHistory Q Y) (a : Q) : IsOpen (choosing (O:=O) h a) :=
  (isOpenMap_inr _ (isOpen_discrete _)).preimage (continuous_apply h)

omit [Fintype Q] [Fintype Y] [DiscreteTopology Q] in
theorem defer_open (h : PublicHistory Q Y) : IsOpen (deferEvent (O:=O) h) :=
  (isOpenMap_inl _ (isOpenMap_inl _ isOpen_univ)).preimage (continuous_apply h)

omit [Fintype Q] [Fintype Y] [DiscreteTopology Q] in
theorem bad_open (h : PublicHistory Q Y) {G : Set O} (hc : IsClosed G) : IsOpen (badEvent h G) :=
  (isOpenMap_inl _ (isOpenMap_inr _ hc.isOpen_compl)).preimage (continuous_apply h)

variable [MeasurableSpace (Plan Q Y O)]

def stopMass (err : Bool) (U : ℝ) (G : Set O) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (μ : Measure (Plan Q Y O)) :=
  if err then μ (S∩badEvent h G) else ENNReal.ofReal U*μ (S∩deferEvent h)

def chargeLaw (E : Environment Q Y O) (U : ℝ) (err : Bool) : ℕ→PublicHistory Q Y→Set (Plan Q Y O)→Measure (Plan Q Y O)→ℝ≥0∞
  | 0,h,S,μ => stopMass err U E.good h S μ +
      ∑ q : Q, (if err then 0 else ENNReal.ofReal U)*μ (S∩choosing h q)
  | k+1,h,S,μ => stopMass err U E.good h S μ +
      ∑ q : Q, ((if err then 0 else ENNReal.ofReal (1+U*(E.obs q).mass none))*μ (S∩choosing h q)+
        ∑ y : Y, ENNReal.ofReal ((E.obs q).mass (some y))*
          chargeLaw E U err k (h++[(q,y)]) (S∩choosing h q) μ)

variable [PseudoMetrizableSpace (Plan Q Y O)] [BorelSpace (Plan Q Y O)]

private theorem lsc_scale {Z : Type*} [TopologicalSpace Z] {f : Z→ℝ≥0∞} (lsc : LowerSemicontinuous f) (a : ℝ) :
    LowerSemicontinuous fun z => ENNReal.ofReal a*f z :=
  (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous lsc (fun _ _ le => mul_le_mul_left' le _)

theorem chargeLaw_lsc (E : Environment Q Y O) (closed : IsClosed E.good) (U : ℝ) (err : Bool)
    (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (op : IsOpen S) :
    LowerSemicontinuous fun p : ProbabilityMeasure (Plan Q Y O) => chargeLaw E U err k h S p := by
  have stop (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (op : IsOpen S) :
      LowerSemicontinuous fun p : ProbabilityMeasure (Plan Q Y O) => stopMass err U E.good h S p := by
    cases err
    · exact lsc_scale (open_report_mass_lsc (op.inter (defer_open h))) U
    · exact open_report_mass_lsc (op.inter (bad_open h closed))
  have scaled (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (op : IsOpen S) (q : Q) (u : ℝ) :
      LowerSemicontinuous fun p : ProbabilityMeasure (Plan Q Y O) =>
        (if err then 0 else ENNReal.ofReal u)*(p:Measure _) (S∩choosing h q) := by
    cases err
    · exact lsc_scale (open_report_mass_lsc (op.inter (choosing_open h q))) _
    · simpa using (continuous_const : Continuous fun _ : ProbabilityMeasure (Plan Q Y O) => (0:ℝ≥0∞)).lowerSemicontinuous
  induction k generalizing h S with
  | zero => exact (stop h S op).add (lowerSemicontinuous_sum fun q _ => scaled h S op q U)
  | succ k ih =>
    apply (stop h S op).add
    apply lowerSemicontinuous_sum;intro q _
    apply (scaled h S op q _).add
    apply lowerSemicontinuous_sum;intro y _
    exact lsc_scale (ih _ _ (op.inter (choosing_open h q))) _

variable [T2Space (Plan Q Y O)] [CompactSpace (Plan Q Y O)]
/-- The same lottery is good for the full family if every finite selection
of cost and direct-error constraints can be met. -/
theorem finite_subfamilies {Θ : Type*} (E : Θ→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (U : ℝ) (k : ℕ) (err : Θ→Bool) (bound : Θ→ℝ≥0∞) :
    (∃ p : ProbabilityMeasure (Plan Q Y O),∀ i,chargeLaw (E i) U (err i) k [] Set.univ p≤bound i) ↔
    ∀ D : Finset Θ,∃ p : ProbabilityMeasure (Plan Q Y O),∀ i∈D,chargeLaw (E i) U (err i) k [] Set.univ p≤bound i := by
  constructor
  · rintro ⟨p,ok⟩ D; exact ⟨p,fun i _ => ok i⟩
  · intro localSolvers
    letI : CompactSpace (ProbabilityMeasure (Plan Q Y O)) := compact_report_laws
    let K i := {p : ProbabilityMeasure (Plan Q Y O) | chargeLaw (E i) U (err i) k [] Set.univ p≤bound i}
    have hc i : IsClosed (K i) := (chargeLaw_lsc (E i) (closed i) U (err i) k [] Set.univ isOpen_univ).isClosed_preimage _
    obtain ⟨p,_,ok⟩ := isCompact_univ.inter_iInter_nonempty K hc fun D => by
      obtain ⟨p,ok⟩ := localSolvers D
      exact ⟨p,Set.mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ok i hi⟩
    exact ⟨p,mem_iInter.mp ok⟩

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
