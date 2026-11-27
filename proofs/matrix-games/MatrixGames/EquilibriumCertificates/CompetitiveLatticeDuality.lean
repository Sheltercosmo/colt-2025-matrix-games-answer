import MatrixGames.EquilibriumCertificates.LatticeFiniteEquivalence

/-! # All finite priors characterize one common policy on the full lattice -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
open Set Filter Topology TopologicalSpace MeasureTheory Finset
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {Θ Q Y O : Type} [Fintype Q] [Nonempty Q] [Nonempty O] [DecidableEq Y]
  [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O] [MeasurableSpace (Plan Q Y O)]
  [T2Space (Plan Q Y O)] [PseudoMetrizableSpace (Plan Q Y O)] [CompactSpace (Plan Q Y O)] [BorelSpace (Plan Q Y O)]

def feasible (E : Θ→Environment Q Y O) (t : Θ→ℝ) (k : ℕ) (r δ : ℝ) : Prop :=
  ∃ p : ProbabilityMeasure (Plan Q Y O), ∀ i, chargeLaw false (E i) k [] Set.univ p≤ENNReal.ofReal (r*t i) ∧
    chargeLaw true (E i) k [] Set.univ p≤ENNReal.ofReal δ

def listModel (E : Θ→Environment Q Y O) (D : Finset Θ) := fun i : D => E i.val

structure Prices (E : Θ→Environment Q Y O) where
  list : Finset Θ
  nonempty : list.Nonempty
  cost : list→ℝ
  error : list→ℝ
  cost_nonneg : ∀ i,0≤cost i
  normalized : ∑ i,cost i=1
  error_nonneg : ∀ i,0≤error i

def priceValue (E : Θ→Environment Q Y O) (t : Θ→ℝ) (k : ℕ) (δ : ℝ) (v : Prices E) :=
  priorValue (observations (listModel E v.list)) (accepts (listModel E v.list)) k
    (fun i => v.cost i/t i.val) v.error - δ*(∑ i,v.error i)

/-- No uniform support bound for the observation laws is required. Every
finite prior uses the union of its supported bins and exact compatibility of
the full report sets. The two priors can have different supports. -/
theorem competitive_lattice_feasibility (E : Θ→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (t : Θ→ℝ) (tp : ∀ i,0<t i) (k : ℕ) {r δ : ℝ} (hr : 0≤r) (hd : 0<δ) :
    feasible E t k r δ ↔ ∀ w : Prices E,priceValue E t k δ w≤r := by
  classical
  constructor
  · rintro ⟨p,all⟩ w
    let F := listModel E w.list
    haveI : Nonempty w.list := w.nonempty.to_subtype
    obtain ⟨P,hP⟩ := collapse_lattice_law F (fun i => closed i.val) k p
    have cost (i : w.list) : charge (localExperiment F) P (.inl i) ≤ r*t i.val := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr (tp i.val).le)).mp
      exact (hP (.inl i)).symm.le.trans (all i.val).1
    have err (i : w.list) : charge (localExperiment F) P (.inr i) ≤δ := by
      apply (ENNReal.ofReal_le_ofReal_iff hd.le).mp
      exact (hP (.inr i)).symm.le.trans (all i.val).2
    let c := fun i : w.list => w.cost i/t i.val
    have lower := bellman_lower (localExperiment F) k (Sum.elim c w.error) P
    change priorValue (observations F) (accepts F) k c w.error - δ*(∑ i,w.error i)≤r
    apply sub_le_iff_le_add.mpr
    apply lower.trans
    rw [price,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    apply add_le_add
    · calc _ ≤ ∑ i,c i*(r*t i.val) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cost i) (div_nonneg (w.cost_nonneg i) (tp i.val).le)
           _ = ∑ i,r*w.cost i := by
             apply sum_congr rfl; intro i _
             dsimp [c]; field_simp [(tp i.val).ne']; ring
           _ = r := by rw [←mul_sum,w.normalized,mul_one]
    · rw [mul_sum]
      exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (err i) (w.error_nonneg i)).trans_eq (mul_comm ..)
  · intro all
    apply (finite_subfamilies E closed k _ _).mpr
    intro D
    by_cases empty : D=∅
    · subst D
      let z : Plan Q Y O := fun _ => .inl (Classical.choice inferInstance)
      exact ⟨⟨Measure.dirac z,inferInstance⟩,by simp⟩
    have many := Finset.nonempty_iff_ne_empty.mpr empty
    haveI : Nonempty D := many.to_subtype
    let F := listModel E D
    have h := (competitive_finite_prior (observations F) (accepts F) (fun i => t i.val) (fun i => tp i.val) k hr hd).mpr
    have ok : ∃ P : Policy Q (commonBins F) (Profile (accepts F)) Unit k,
        (∀ i : D,charge (localExperiment F) P (.inl i)≤r*t i.val) ∧ ∀ i : D,charge (localExperiment F) P (.inr i)≤δ := by
      apply h
      intro π e nπ tot ne _
      exact sub_le_iff_le_add.mp (all ⟨D,many,π,e,nπ,tot,ne⟩)
    obtain ⟨P,cost,err⟩ := ok
    obtain ⟨p,hp⟩ := extend_lattice_law F (fun i => closed i.val) k P
    refine ⟨p,fun i hi => ?_⟩
    let j : D := ⟨i,hi⟩
    exact ⟨(hp (.inl j)).le.trans (ENNReal.ofReal_le_ofReal (cost j)),
      (hp (.inr j)).le.trans (ENNReal.ofReal_le_ofReal (err j))⟩

/-- The infimum worst-budget ratio over all common private-plan laws in one
bounded lattice experiment. -/
def optimalLevel (E : Θ→Environment Q Y O) (t : Θ→ℝ) (k : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ r : ℝ,0≤r ∧ feasible E t k r δ ∧ v=ENNReal.ofReal r}

/-- Exact finite-prior Bellman formula for an entire level, including every
real matrix and every noise assignment indexing the environment family. -/
theorem competitive_lattice_value (E : Θ→Environment Q Y O) (closed : ∀ i,IsClosed (E i).good)
    (t : Θ→ℝ) (tp : ∀ i,0<t i) (k : ℕ) {δ : ℝ} (hd : 0<δ) :
    optimalLevel E t k δ = ⨆ w : Prices E,ENNReal.ofReal (priceValue E t k δ w) := by
  let d := ⨆ w : Prices E,ENNReal.ofReal (priceValue E t k δ w)
  apply le_antisymm
  · by_cases infinite : d=⊤
    · exact le_top.trans_eq infinite.symm
    · have hd' := ENNReal.ofReal_toReal infinite
      apply le_trans (sInf_le (a:=ENNReal.ofReal d.toReal) ?_) hd'.le
      refine ⟨d.toReal,ENNReal.toReal_nonneg,(competitive_lattice_feasibility E closed t tp k ENNReal.toReal_nonneg hd).mpr (fun w => ?_),rfl⟩
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      exact (le_iSup (fun w : Prices E => ENNReal.ofReal (priceValue E t k δ w)) w).trans_eq hd'.symm
  · apply le_sInf; rintro z ⟨r,hr,ok,rfl⟩
    exact iSup_le fun w => ENNReal.ofReal_le_ofReal ((competitive_lattice_feasibility E closed t tp k hr hd).mp ok w)

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
