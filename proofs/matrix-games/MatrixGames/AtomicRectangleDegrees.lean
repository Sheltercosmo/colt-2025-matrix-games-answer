import MatrixGames.AtomicProjectionBound
import MatrixGames.IndependentBasisTests

/-! An overdetermined optimal vertex contains an actual all-atomic rectangle.
Bounding the row and column degrees of the atom mask bounds its tight set. -/

open MeasureTheory Set Finset
open Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

private theorem fixed_test_atomic (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (I J : Finset (Fin (n+1))) (i j : Fin (n+1)) :
    ∀ᵐ A ∂iidColumns μ (n+1), i ∉ I → (pack (I,J) A).1 j ≠ 0 →
      rowDot (A i) (pack (I,J) A).1 = (pack (I,J) A).2 → A i j ∈ atomSet μ := by
  classical
  by_cases hi : i ∈ I
  · exact Filter.Eventually.of_forall (fun _ hh => (hh hi).elim)
  let U := Fin (n+1)
  let ν := Measure.pi fun _ : U => μ
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let H : Set (((U → ℝ) × ℝ) × (U → ℝ)) :=
    {z | (z.1.1 j ≠ 0 ∧ rowDot z.2 z.1.1 = z.1.2) ∧ z.2 j ∉ atomSet μ}
  have hm : MeasurableSet H := by
    apply MeasurableSet.inter _ ((atomSet_countable μ).measurableSet.compl.preimage
      ((measurable_pi_apply j).comp measurable_snd))
    apply MeasurableSet.inter
    · exact ((measurableSet_singleton (0:ℝ)).compl.preimage
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)))
    · apply measurableSet_eq_fun _ (measurable_snd.comp measurable_fst)
      apply Finset.measurable_sum
      intro k _
      exact ((measurable_pi_apply k).comp measurable_snd).mul
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
  have zero (q : U → ℝ) (v : ℝ) : ν {r | ((q,v),r) ∈ H} ≤ 0 := by
    by_cases hq : q j = 0
    · simp [H,hq]
    · apply (measure_mono (t := {r | rowDot r q = v ∧ r j ∉ atomSet μ}) _).trans_eq
        (diffuse_hit_null μ q v j hq)
      exact fun r hr => ⟨hr.1.2,hr.2⟩
  have dis : Disjoint I {i} := by simpa
  have bd := BasisTests.test_bound ν I J {i} dis H hm 0
  have z : iidColumns μ (n+1) (BasisTests.tests ν I J {i} H 0) = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa using bd
  filter_upwards [ae_iff.mpr (show iidColumns μ (n+1)
    {A | ¬ A ∉ BasisTests.tests ν I J {i} H 0} = 0 by simpa using z)] with A ha
  intro _ hq ht
  by_contra hh
  apply ha
  refine ⟨zero _ _,?_⟩
  intro u hu
  obtain rfl : u = i := Finset.mem_singleton.mp hu
  exact ⟨⟨hq,ht⟩,hh⟩

/-- Almost surely, every optimal minimizing vertex admits a basis such that
every cell in the product of its extra tight rows and its positive support is
an atom. The same full-measure event covers all vertices and all values. -/
theorem ae_vertex_atomic_rectangle (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ v p q, RowOptimalAt A v p →
      IsVertex (ColOptimalAt A v) q → ∃ I ⊆ tightRows A v q,
        I.card = (support q).card ∧
        ∀ i ∈ tightRows A v q \ I, ∀ j ∈ support q, A i j ∈ atomSet μ := by
  classical
  have H := ae_all_iff.mpr fun I => ae_all_iff.mpr fun J => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun j => fixed_test_atomic μ (n := n) I J i j
  filter_upwards [H] with A ha
  intro v p q hp hq
  obtain ⟨I,hI,hcard,hpack⟩ := BasisTests.recover hp hq
  refine ⟨I,hI,hcard,?_⟩
  intro i hi j hj
  have Hrow := ha I (support q) i j (Finset.mem_sdiff.mp hi).2
  rw [hpack] at Hrow
  exact Hrow (ne_of_gt (mem_filter.mp hj).2) (mem_filter.mp (mem_sdiff.mp hi).1).2

/-- A board with at most m atom cells per row and per column can only have
surplus vertices with at most 2m tight rows, almost surely. -/
theorem ae_surplus_dimensions (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ m : ℕ,
      (∀ i, (univ.filter (fun j => A i j ∈ atomSet μ)).card ≤ m) →
      (∀ j, (univ.filter (fun i => A i j ∈ atomSet μ)).card ≤ m) →
      ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
        (support q).card < (tightRows A v q).card → (support q).card ≤ m ∧
          (tightRows A v q).card - (support q).card ≤ m := by
  classical
  filter_upwards [ae_vertex_atomic_rectangle μ n] with A ha
  intro m hr hc v p q hp hq hs
  obtain ⟨I,hI,hcard,hrect⟩ := ha v p q hp hq
  have hdiff := Finset.card_sdiff hI
  have he : (tightRows A v q \ I).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := he
  have hS : (support q).card ≤ m := (Finset.card_le_card
    (show support q ⊆ univ.filter (fun j => A i j ∈ atomSet μ) from
      fun j hj => mem_filter.mpr ⟨mem_univ _,hrect i hi j hj⟩)).trans (hr i)
  have hqpos : ∃ j, 0 < q j := by
    by_contra hno
    have hsum := Finset.sum_nonpos (s := univ) (fun j _ => le_of_not_gt (fun h => hno ⟨j,h⟩))
    linarith [hq.1.1.2]
  obtain ⟨j,hj⟩ := hqpos
  have hT : (tightRows A v q \ I).card ≤ m := (Finset.card_le_card
    (show tightRows A v q \ I ⊆ univ.filter (fun u => A u j ∈ atomSet μ) from
      fun u hu => mem_filter.mpr ⟨mem_univ _,hrect u hu j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩)).trans (hc j)
  exact ⟨hS,by omega⟩

theorem ae_surplus_degrees (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ m : ℕ,
      (∀ i, (univ.filter (fun j => A i j ∈ atomSet μ)).card ≤ m) →
      (∀ j, (univ.filter (fun i => A i j ∈ atomSet μ)).card ≤ m) →
      ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
        (support q).card < (tightRows A v q).card → (tightRows A v q).card ≤ 2*m := by
  filter_upwards [ae_surplus_dimensions μ n] with A h
  intro m hr hc v p q hp hq hs
  obtain ⟨h₁,h₂⟩ := h m hr hc v p q hp hq hs
  omega

end GameUniqueness.AtomicBridge
