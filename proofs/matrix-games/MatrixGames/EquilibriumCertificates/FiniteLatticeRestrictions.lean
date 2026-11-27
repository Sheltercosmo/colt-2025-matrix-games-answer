import MatrixGames.EquilibriumCertificates.LatticePolicyCharges
import MatrixGames.EquilibriumCertificates.CompetitiveFinitePrior
import MatrixGames.EquilibriumCertificates.PrecommittedExperimentPlans

/-! # Restricting a public lattice experiment to a finite environment list -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
open Set MeasureTheory Finset
open scoped NNReal ENNReal BigOperators
noncomputable section
universe u
variable {I : Type*} {Q Y O : Type u} [Fintype I] [Fintype Q]

def deterministicCharge (err : Bool) (E : Environment Q Y O) (p : Plan Q Y O) :
    ℕ→PublicHistory Q Y→ℝ≥0∞
  | 0,_ => 0
  | k+1,h => by
    classical
    exact match p h with
    | .inl o => if err=true ∧ o∉E.good then 1 else 0
    | .inr q => (if err then 0 else 1) +
        ∑ y∈E.bins q,(E.prob q y:ℝ≥0∞)*deterministicCharge err E p k (h++[(q,y)])

variable [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O]
  [MeasurableSpace (Plan Q Y O)] [OpensMeasurableSpace (Plan Q Y O)]

omit [Fintype I] in
open Classical in
theorem dirac_charge (err : Bool) (E : Environment Q Y O) (closed : IsClosed E.good)
    (p : Plan Q Y O) (k : ℕ) (h : PublicHistory Q Y) (S : Set (Plan Q Y O)) (ms : MeasurableSet S) :
    chargeLaw err E k h S (Measure.dirac p) =
      if p∈S then deterministicCharge err E p k h else 0 := by
  classical
  induction k generalizing h S with
  | zero => simp [chargeLaw,deterministicCharge]
  | succ k ih =>
    have mq (q : Q) := ms.inter (query_open (O:=O) h q).measurableSet
    have mi := ms.inter (invalid_open h E closed).measurableSet
    simp only [chargeLaw,Measure.dirac_apply' _ mi,Measure.dirac_apply' _ (mq _)]
    simp_rw [ih _ _ (mq _)]
    by_cases hs : p∈S
    · rcases eqn : p h with o|q
      · by_cases hg : o∈E.good <;> cases err <;>
          simp [queryEvent,invalidEvent,hs,eqn,hg,deterministicCharge,Set.indicator_apply]
      · simp only [if_pos hs,deterministicCharge,eqn]
        rw [Finset.sum_eq_single q]
        · cases err <;> simp [queryEvent,invalidEvent,hs,eqn,Set.indicator_apply]
        · intro j _ jne
          cases err <;> simp [queryEvent,hs,eqn,Ne.symm jne,Set.indicator_apply]
        · simp
    · simp [hs,Set.indicator_apply]

variable [DecidableEq Y]
/-- A common alphabet is the union of the actually supported public bins,
with no additional information about the environment in an observation. -/
def commonBins (E : I→Environment Q Y O) : Finset Y :=
  univ.biUnion fun i => univ.biUnion (E i).bins

omit [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O] [MeasurableSpace (Plan Q Y O)]
  [OpensMeasurableSpace (Plan Q Y O)] in
theorem bins_subset (E : I→Environment Q Y O) (i : I) (q : Q) : (E i).bins q ⊆ commonBins E := by
  classical
  intro y hy
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨q,mem_univ _,hy⟩⟩

omit [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O] [MeasurableSpace (Plan Q Y O)]
  [OpensMeasurableSpace (Plan Q Y O)] in
theorem sum_common {M : Type*} [AddCommMonoid M] (E : I→Environment Q Y O) (i : I) (q : Q)
    (f : Y→M) (outside : ∀ y,y∉(E i).bins q → f y=0) :
    (∑ b : commonBins E, f b.val)=∑ y∈(E i).bins q,f y := by
  classical
  rw [Finset.sum_coe_sort]
  exact (sum_subset (bins_subset E i q) (fun y _ hy => outside y hy)).symm

def observations (E : I→Environment Q Y O) (i : I) (q : Q) : Lottery (commonBins E) where
  mass b := ((E i).prob q b.val:ℝ)
  nonneg b := NNReal.coe_nonneg _
  total := by
    rw [sum_common E i q (fun y => ((E i).prob q y:ℝ)) (fun y hy => by simp [(E i).outside q y hy])]
    exact_mod_cast (E i).total q

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
