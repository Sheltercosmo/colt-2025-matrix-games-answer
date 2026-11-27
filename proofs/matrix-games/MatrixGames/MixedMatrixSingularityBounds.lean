import MatrixGames.AtomicProjectionBound
import MatrixGames.RectangularRankDefect
import MatrixGames.BinomialSingularityTransform

open MeasureTheory Set Finset Classical Module
open scoped BigOperators ENNReal

namespace GameUniqueness.AtomicBridge

private def sparse (N K : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ J ∈ maskBall (∅ : Finset (Fin N)) K,
    ¬ LinearIndependent ℝ (fun j : J => fun i => A i j)}

private theorem sparse_measurable (N K : ℕ) : MeasurableSet (sparse N K) := by
  simp only [sparse,setOf_exists,setOf_and]
  apply MeasurableSet.iUnion
  intro J
  apply MeasurableSet.inter
  · by_cases h : J ∈ maskBall (∅ : Finset (Fin N)) K <;> simp [h]
  · exact (isOpen_setOf_linearIndependent (𝕜 := ℝ) (E := Fin N → ℝ) (ι := J)).measurableSet.compl.preimage
      (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i =>
        (measurable_pi_apply j.val).comp (measurable_pi_apply i))

private theorem sparse_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a < 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ a) (N K : ℕ) :
    iidColumns μ N (sparse N K) ≤ (maskBall (∅ : Finset (Fin N)) K).card *
      (a^(N-K+1)/(1-a)) := by
  let B := maskBall (∅ : Finset (Fin N)) K
  let E (J : Finset (Fin N)) := {A : Fin N → Fin N → ℝ |
    ¬ LinearIndependent ℝ (fun j : J => fun i => A i j)}
  have band (J : Finset (Fin N)) (hJ : J ∈ B) : iidColumns μ N (E J) ≤ a^(N-K+1)/(1-a) := by
    let θ : Fin J.card ↪ Fin N := J.equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let ν := Measure.pi fun _ : Fin N => μ
    letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    let f := fun (A : Fin N → Fin N → ℝ) (j : Fin J.card) (i : Fin N) => A i (θ j)
    have MP : MeasurePreserving f (iidColumns μ N) (RectangularBand.iid μ N J.card) :=
      (TieRates.iid_restrict ν θ).comp (iidColumns_transpose μ N)
    let D := {x : Fin J.card → Fin N → ℝ | ¬ LinearIndependent ℝ x}
    have hm : MeasurableSet D :=
      (isOpen_setOf_linearIndependent (𝕜 := ℝ) (E := Fin N → ℝ) (ι := Fin J.card)).measurableSet.compl
    have eqn : E J = f ⁻¹' D := by
      ext A
      exact not_congr ((linearIndependent_equiv J.equivFin.symm).symm)
    have hk : J.card ≤ N := by simpa using Finset.card_le_univ J
    have hK : J.card ≤ K := by simpa [B,maskBall,show symmDiff J ∅ = J from symmDiff_bot J] using hJ
    rw [eqn,MP.measure_preimage hm.nullMeasurableSet]
    apply (RectangularDefect.dependent_le_geom μ a ha.le atoms J.card N hk).trans
    rw [div_eq_mul_inv,← ENNReal.tsum_geometric]
    exact mul_le_mul' (pow_le_pow_right_of_le_one' ha.le (by omega))
      (ENNReal.sum_le_tsum (Finset.range J.card))
  have cover : sparse N K ⊆ ⋃ J ∈ B, E J := by
    rintro A ⟨J,hJ,h⟩
    exact mem_iUnion₂.mpr ⟨J,hJ,h⟩
  calc
    _ ≤ iidColumns μ N (⋃ J ∈ B, E J) := measure_mono cover
    _ ≤ ∑ J ∈ B, iidColumns μ N (E J) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _J ∈ B, a^(N-K+1)/(1-a) := sum_le_sum band
    _ = _ := by simp [B,nsmul_eq_mul]

theorem span_event_meas {I J : Type*} [Fintype I] [Fintype J] : MeasurableSet
    {z : (I → J → ℝ) × (J → ℝ) |
      z.2 ∈ Submodule.span ℝ (range z.1)} := by
  let D := (I → J → ℝ) × (J → ℝ)
  let Q := I → ℝ
  let G (k : ℕ) : Set D := {z | ∃ c ∈ Metric.closedBall (0 : Q) (k:ℝ), ∑ i, c i • z.1 i = z.2}
  have hc (k : ℕ) : IsClosed (G k) := by
    let S := Metric.closedBall (0 : Q) (k:ℝ)
    letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let T : Set (D × S) := {w | ∑ i, w.2.val i • w.1.1 i = w.1.2}
    have hT : IsClosed T := by
      change IsClosed {w : (((I → J → ℝ) × (J → ℝ)) × S) |
        ∑ i, w.2.val i • w.1.1 i = w.1.2}
      apply isClosed_eq _ (continuous_snd.comp continuous_fst)
      apply continuous_finset_sum
      intro i _
      exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
        ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    have eqn : Prod.fst '' T = G k := by
      ext z
      constructor
      · rintro ⟨⟨_,c⟩,h,rfl⟩
        exact ⟨c.val,c.property,h⟩
      · rintro ⟨c,hc,h⟩
        exact ⟨(z,⟨c,hc⟩),h,rfl⟩
    rw [←eqn]
    exact isClosedMap_fst_of_compactSpace T hT
  have eqn : {z : D | z.2 ∈ Submodule.span ℝ (range z.1)} = ⋃ k, G k := by
    ext z
    constructor
    · rintro hz
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
      obtain ⟨k,hk⟩ := exists_nat_gt ‖c‖
      exact mem_iUnion.mpr ⟨k,c,by simpa [Metric.mem_closedBall] using hk.le,hc⟩
    · intro hz
      obtain ⟨k,c,_,hc⟩ := mem_iUnion.mp hz
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,hc⟩
  rw [eqn]
  exact MeasurableSet.iUnion fun k => (hc k).measurableSet

private theorem orthogonal_dense {N K : ℕ} {A : Fin N → Fin N → ℝ}
    (hA : A ∉ sparse N K) {q : Fin N → ℝ} (hq : q ≠ 0)
    (hker : ∀ i, rowDot (A i) q = 0) :
    K ≤ (univ.filter fun i => q i ≠ 0).card := by
  let J := univ.filter fun i => q i ≠ 0
  by_contra! hn
  have hJ : J ∈ maskBall (∅ : Finset (Fin N)) K := by
    simpa [maskBall,show symmDiff J ∅ = J from symmDiff_bot J] using hn.le
  apply hA
  refine ⟨J,hJ,?_⟩
  intro hli
  have hz : ∑ j : J, q j • (fun i => A i j) = 0 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [← Finset.sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => q j*A i j)]
    rw [Finset.sum_subset (Finset.subset_univ J) (f := fun j => q j * A i j) (by
      intro j _ hj
      have : q j = 0 := by simpa [J] using hj
      simp [this])]
    simpa [rowDot,mul_comm] using hker i
  have zero := Fintype.linearIndependent_iff.mp hli (fun j => q j) hz
  apply hq
  funext i
  change q i = 0
  by_cases hi : q i = 0
  · exact hi
  · exact zero ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem span_zero {I J : Type*} [Fintype I] [Fintype J] {B : I → J → ℝ} {q r : J → ℝ}
    (hk : ∀ i, rowDot (B i) q = 0) (hr : r ∈ Submodule.span ℝ (range B)) :
    rowDot r q = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hr
  change (∑ j, (∑ i, c i • B i) j * q j) = 0
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change ∑ i, c i * rowDot (B i) q = 0
  simp [hk]

private theorem singular_has_redundant {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : A ∈ TieRates.singular (n+1)) :
    ∃ i, A i ∈ Submodule.span ℝ (range (omitRow i A)) := by
  have hl : ¬ LinearIndependent ℝ A := by
    intro h
    exact ((Matrix.isUnit_iff_isUnit_det (A : Matrix _ _ ℝ)).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero hA
  rw [linearIndependent_iff_not_mem_span] at hl
  push_neg at hl
  obtain ⟨i,hi⟩ := hl
  refine ⟨i,Submodule.span_mono ?_ hi⟩
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (show j ≠ i from hj.2)
  exact ⟨l,congrArg A hl⟩

/-- The singular event splits into a sparse column dependency and an independent
row orthogonal to a dense normal. No measurable choice of normal is needed. -/
theorem singular_at_size (μ : Measure ℝ) [IsProbabilityMeasure μ] (n K : ℕ)
    (a : ℝ≥0∞) (ha : a < 1) (atoms : ∀ x : ℝ, μ {x} ≤ a) :
    iidColumns μ (n+1) (TieRates.singular (n+1)) ≤
      (maskBall (∅ : Finset (Fin (n+1))) K).card * (a^(n+1-K+1)/(1-a)) +
      (n+1:ℕ)*(atomMass μ)^K := by
  let U := Fin (n+1)
  let R := U → ℝ
  let ν := Measure.pi fun _ : U => μ
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let put (i : U) (z : (Fin n → R) × R) : U → R :=
    i.insertNth (α := fun _ => R) z.2 z.1
  have hput (i : U) : Measurable (put i) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j=i
    · subst j
      simpa [put,Fin.insertNth_apply_same] using
        (measurable_snd : Measurable (@Prod.snd (Fin n → R) R))
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [put,Fin.insertNth_apply_succAbove] using
        (measurable_pi_apply l).comp (measurable_fst : Measurable (@Prod.fst (Fin n → R) R))
  let H (i : U) : Set ((Fin n → R) × R) :=
    {z | z.2 ∈ Submodule.span ℝ (range z.1) ∧ put i z ∉ sparse (n+1) K}
  have hm (i : U) : MeasurableSet (H i) :=
    span_event_meas.inter ((sparse_measurable _ K).compl.preimage (hput i))
  have bound (i : U) (D : Fin n → R) : ν (Prod.mk D ⁻¹' H i) ≤ (atomMass μ)^K := by
    by_cases hn : (Prod.mk D ⁻¹' H i).Nonempty
    · obtain ⟨r₀,hr₀⟩ := hn
      let M : Matrix (Fin n) U ℝ := D
      have neker : LinearMap.ker M.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
        (by simp [U,finrank_pi])
      obtain ⟨q,hk,hq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot neker
      have hker (j : Fin n) : rowDot (D j) q = 0 := congrFun hk j
      have hfull (j : U) : rowDot (put i (D,r₀) j) q = 0 := by
        by_cases hj : j = i
        · subst j
          simpa [put,Fin.insertNth_apply_same] using span_zero hker hr₀.1
        · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
          simpa [put,Fin.insertNth_apply_succAbove] using hker l
      let J := univ.filter fun j => q j ≠ 0
      have hJ : K ≤ J.card := orthogonal_dense hr₀.2 hq hfull
      apply (measure_mono (t := {r | rowDot r q = 0}) (fun r hr => span_zero hker hr.1)).trans
      exact (rowDot_atom_le μ q 0 J (fun j hj => (mem_filter.mp hj).2)).trans
        (pow_le_pow_right_of_le_one' (atomMass_le_one μ) hJ)
    · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  have coverage : TieRates.singular (n+1) ⊆ sparse (n+1) K ∪
      ⋃ i : U, (fun (A : U → R) => (omitRow i A,A i)) ⁻¹' H i := by
    intro A hA
    by_cases hs : A ∈ sparse (n+1) K
    · exact Or.inl hs
    obtain ⟨i,hi⟩ := singular_has_redundant hA
    refine Or.inr (mem_iUnion.mpr ⟨i,hi,?_⟩)
    have he : put i (omitRow i A,A i) = A := by
      funext j
      by_cases hj : j=i
      · subst j
        exact Fin.insertNth_apply_same _ _ _
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
        exact Fin.insertNth_apply_succAbove _ _ _ _
    simpa only [he] using hs
  exact (iid_deletion_list_bound ν id H hm _ bound _ _ coverage).trans
    (add_le_add_right (sparse_le μ a ha atoms (n+1) K) _)

end GameUniqueness.AtomicBridge
