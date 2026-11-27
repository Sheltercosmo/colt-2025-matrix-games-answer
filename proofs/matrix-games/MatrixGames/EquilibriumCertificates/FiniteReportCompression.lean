import MatrixGames.EquilibriumCertificates.FinitePriorRecursion
import MatrixGames.EquilibriumCertificates.GatedSampling

/-! # Exact compression of randomized reports on finitely many alternatives

At a terminal history a learner may draw its answer from an arbitrary
probability law on pairs of mixed strategies. The joint acceptance pattern
across finitely many boards is a finite partition into measurable sets.
Placing each cell's probability on one representative preserves all of
these success probabilities exactly. -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {I O : Type*} [Fintype I] [Nonempty O] [MeasurableSpace O]

def reportClass (good : I → O → Prop) (s : Profile good) : Set O := {o | signature good o =s.val}

omit [Nonempty O] in
private theorem class_measurable (good : I → O → Prop) (mg : ∀ i,MeasurableSet {o | good i o})
    (s : Profile good) : MeasurableSet (reportClass good s) := by
  classical
  have eq : reportClass good s=⋂ i, if i∈s.val then {o | good i o} else {o | ¬good i o} := by
    ext o
    simp only [Set.mem_iInter]
    constructor
    · intro h i
      change signature good o=s.val at h
      by_cases hi : i∈s.val
      · simp only [if_pos hi,Set.mem_setOf_eq]
        have mem : i∈signature good o := h ▸ hi
        exact (Finset.mem_filter.mp mem).2
      · simp only [if_neg hi,Set.mem_setOf_eq]
        intro yes
        exact hi (h ▸ Finset.mem_filter.mpr ⟨mem_univ i,yes⟩)
    · intro h
      apply Finset.ext
      intro i
      by_cases hi : i∈s.val
      · simpa [hi,signature] using h i
      · simpa [hi,signature] using h i
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  split
  · exact mg i
  · exact (mg i).compl

omit [Nonempty O] [MeasurableSpace O] in
private theorem class_disjoint (good : I → O → Prop) :
    Pairwise (fun a b => Disjoint (reportClass good a) (reportClass good b)) := by
  intro a b neq
  apply Set.disjoint_left.mpr
  intro o ha hb
  exact neq (Subtype.ext (ha.symm.trans hb))

omit [Nonempty O] [MeasurableSpace O] in
private theorem class_cover (good : I → O → Prop) : (⋃ s,reportClass good s)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro o
  exact Set.mem_iUnion.mpr ⟨⟨signature good o,o,rfl⟩,rfl⟩

def compress (μ : Measure O) [IsProbabilityMeasure μ] (good : I → O → Prop)
    (mg : ∀ i, MeasurableSet {o | good i o}) : Lottery (Profile good) where
  mass s := μ.real (reportClass good s)
  nonneg _ := measureReal_nonneg
  total := by
    rw [←measureReal_iUnion_fintype (class_disjoint good) (class_measurable good mg),
      class_cover,measureReal_univ_eq_one]

omit [Nonempty O] in
/-- The finite lottery on representatives reproduces every original marginal
success probability, with no discretization error. -/
theorem compressed_success (μ : Measure O) [IsProbabilityMeasure μ] (good : I → O → Prop)
    (mg : ∀ i,MeasurableSet {o | good i o}) (i : I) :
    μ.real {o | good i o} = ∑ s : Profile good, if good i (representative good s)
      then (compress μ good mg).mass s else 0 := by
  classical
  let E := fun s : Profile good => if good i (representative good s) then reportClass good s else ∅
  have eq : {o | good i o}=⋃ s,E s := by
    ext o
    simp only [Set.mem_iUnion]
    constructor
    · intro ho
      let s : Profile good := ⟨signature good o,o,rfl⟩
      have hmem : i∈s.val := by simpa [s,signature] using ho
      exact ⟨s,by simp [E,(mem_iff_success good s i).mp hmem,reportClass,s]⟩
    · rintro ⟨s,hs⟩
      by_cases hi : good i (representative good s)
      · have he : signature good o=s.val := by simpa [E,hi,reportClass] using hs
        have mem := (mem_iff_success good s i).mpr hi
        rw [←he] at mem
        exact (Finset.mem_filter.mp mem).2
      · simp [E,hi] at hs
  have sub (s : Profile good) : E s⊆reportClass good s := by dsimp [E]; split <;> simp
  have dj : Pairwise (fun a b => Disjoint (E a) (E b)) := fun a b ne =>
    (class_disjoint good ne).mono (sub a) (sub b)
  have me (s : Profile good) : MeasurableSet (E s) := by
    dsimp [E]; split
    · exact class_measurable good mg s
    · exact MeasurableSet.empty
  rw [eq,measureReal_iUnion_fintype dj me]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : good i (representative good s) <;> simp [h,E,compress]

/-- Specialization to the manuscript's unrestricted pair of strategies and
the exact two unilateral regret inequalities at each finite-prior matrix. -/
theorem compress_equilibrium_reports {n m : ℕ} (boards : I → Fin n → Fin m → ℝ) (ε : ℝ)
    (μ : Measure (AdaptiveExperiment.Answer n m)) [IsProbabilityMeasure μ] :
    let good := fun i (x : AdaptiveExperiment.Answer n m) => Good (boards i) ε x.1 x.2
    ∃ L : Lottery (Profile good), ∀ i,
      μ.real {x | good i x} = ∑ s, if good i (representative good s) then L.mass s else 0 := by
  classical
  dsimp only
  let good := fun i (x : AdaptiveExperiment.Answer n m) => Good (boards i) ε x.1 x.2
  have mg : ∀ i,MeasurableSet {x | good i x} := fun i =>
    AdaptiveExperiment.measurable_good (boards i) ε measurable_fst measurable_snd
  exact ⟨compress μ good mg,compressed_success μ good mg⟩

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
