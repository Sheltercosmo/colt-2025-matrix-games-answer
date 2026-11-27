import MatrixGames.EquilibriumCertificates.FiniteHistoryCompactness
import MatrixGames.EquilibriumCertificates.FiniteExperimentBellman
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Policies on a countable observation lattice with finitely supported cell laws -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
open Set Filter Topology TopologicalSpace MeasureTheory Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Q Y O : Type*} [Fintype Q]

/-- The set of possible observations may depend on the environment and the
query. Every atom carries its original public label in the common alphabet. -/
structure Environment (Q Y O : Type*) where
  bins : Q→Finset Y
  prob : Q→Y→ℝ≥0
  total : ∀ q,(∑ y∈bins q,prob q y)=1
  outside : ∀ q y,y∉bins q → prob q y=0
  good : Set O

variable [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O]
def queryEvent (h : PublicHistory Q Y) (q : Q) : Set (Plan Q Y O) :=
  (fun p => p h) ⁻¹' ({Sum.inr q} : Set (O⊕Q))

def invalidEvent (h : PublicHistory Q Y) (E : Environment Q Y O) : Set (Plan Q Y O) :=
  (fun p => p h) ⁻¹' (Sum.inl '' E.goodᶜ)

omit [Fintype Q] in
theorem query_open (h : PublicHistory Q Y) (q : Q) : IsOpen (queryEvent (O:=O) h q) := by
  have op : IsOpen (Sum.inr '' ({q} : Set Q) : Set (O⊕Q)) := isOpenMap_inr _ (isOpen_discrete _)
  simpa [queryEvent] using op.preimage (continuous_apply h : Continuous fun p : Plan Q Y O => p h)

omit [Fintype Q] [DiscreteTopology Q] in
theorem invalid_open (h : PublicHistory Q Y) (E : Environment Q Y O) (closed : IsClosed E.good) :
    IsOpen (invalidEvent h E) := (isOpenMap_inl _ closed.isOpen_compl).preimage (continuous_apply h)

variable [MeasurableSpace (Plan Q Y O)]

/-- In the bounded competitive experiment an unresolved run abstains at the
horizon. Query counts and direct error probabilities are obtained by summing
the probabilities of the corresponding path cylinders. -/
def chargeLaw (error : Bool) (E : Environment Q Y O) :
    ℕ→PublicHistory Q Y→Set (Plan Q Y O)→Measure (Plan Q Y O)→ℝ≥0∞
  | 0,_,_,_ => 0
  | k+1,h,S,μ =>
    (if error then μ (S∩invalidEvent h E) else 0) +
    ∑ q : Q, ((if error then 0 else μ (S∩queryEvent h q)) +
      ∑ y∈E.bins q, (E.prob q y : ℝ≥0∞)*
        chargeLaw error E k (h++[(q,y)]) (S∩queryEvent h q) μ)

variable [T2Space (Plan Q Y O)] [PseudoMetrizableSpace (Plan Q Y O)] [CompactSpace (Plan Q Y O)]
  [BorelSpace (Plan Q Y O)]

omit [T2Space (Plan Q Y O)] [CompactSpace (Plan Q Y O)] in
theorem chargeLaw_lsc (err : Bool) (E : Environment Q Y O) (closed : IsClosed E.good)
    (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (openS : IsOpen S) :
    LowerSemicontinuous fun p : ProbabilityMeasure (Plan Q Y O) => chargeLaw err E k h S p := by
  induction k generalizing h S with
  | zero => exact continuous_const.lowerSemicontinuous
  | succ k ih =>
    simp only [chargeLaw]
    apply LowerSemicontinuous.add
    · cases err
      · exact continuous_const.lowerSemicontinuous
      · exact open_report_mass_lsc (openS.inter (invalid_open h E closed))
    · apply lowerSemicontinuous_sum; intro q _
      have oq := openS.inter (query_open (O:=O) h q)
      apply LowerSemicontinuous.add
      · cases err
        · exact open_report_mass_lsc oq
        · exact continuous_const.lowerSemicontinuous
      · apply lowerSemicontinuous_sum; intro y _
        exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
          (ih _ _ oq) (fun _ _ le => mul_le_mul_left' le _)

/-- The full bounded-horizon lattice problem is feasible exactly when its
restrictions to all finite environment lists are feasible. The same private
plan law simultaneously controls counts and wrong reports. -/
theorem finite_subfamilies {Θ : Type*} (E : Θ→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (k : ℕ) (cost risk : Θ→ℝ≥0∞) :
    (∃ p : ProbabilityMeasure (Plan Q Y O), ∀ i, chargeLaw false (E i) k [] univ p≤cost i ∧
      chargeLaw true (E i) k [] univ p≤risk i) ↔
    ∀ D : Finset Θ, ∃ p : ProbabilityMeasure (Plan Q Y O), ∀ i∈D, chargeLaw false (E i) k [] univ p≤cost i ∧
      chargeLaw true (E i) k [] univ p≤risk i := by
  constructor
  · rintro ⟨p,h⟩ D; exact ⟨p,fun i _ => h i⟩
  · intro all
    letI : CompactSpace (ProbabilityMeasure (Plan Q Y O)) := compact_report_laws
    let K (i : Θ) := {p : ProbabilityMeasure (Plan Q Y O) | chargeLaw false (E i) k [] univ p≤cost i} ∩
        {p | chargeLaw true (E i) k [] univ p≤risk i}
    have ck (i : Θ) : IsClosed (K i) :=
      ((chargeLaw_lsc false (E i) (closed i) k [] univ isOpen_univ).isClosed_preimage (cost i)).inter
        ((chargeLaw_lsc true (E i) (closed i) k [] univ isOpen_univ).isClosed_preimage (risk i))
    have sol := isCompact_univ.inter_iInter_nonempty K ck (fun D => by
      obtain ⟨p,hp⟩ := all D
      exact ⟨p,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hp i hi⟩)
    obtain ⟨p,_,hp⟩ := sol
    exact ⟨p,fun i => mem_iInter.mp hp i⟩

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
