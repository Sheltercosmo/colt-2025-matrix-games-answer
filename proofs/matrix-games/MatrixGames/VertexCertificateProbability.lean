import MatrixGames.MeasurableBasisCandidate
import MatrixGames.IndependentRowCertificateBounds
import MatrixGames.HammingBallEntropy
import MatrixGames.FiniteMatrixMinimax
import MatrixGames.SupportMaskLocalization
import MatrixGames.ConvexHullBandLaw
import MatrixGames.AtomlessGeneralPosition

/-! Independent-row certificate bound for actual optimal vertices. -/
namespace GameUniqueness
open MeasureTheory Set
open scoped BigOperators ENNReal symmDiff

variable {C : Type*} [Fintype C] {n : ℕ}

def rowDot (r w : C → ℝ) : ℝ := ∑ j, r j * w j

def ColSurplus {R : Type*} [Fintype R] (A : R → C → ℝ) : Prop :=
  ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    (support q).card < (tightRows A v q).card

def UniqueEqualSupport {R : Type*} [Fintype R] (A : R → C → ℝ) : Prop :=
  ∃ v, BothUniqueAt A v ∧ ∃ p q, RowOptimalAt A v p ∧ ColOptimalAt A v q ∧
    (support p).card = (support q).card

def badSupportBoards (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {b | ¬ UniqueEqualSupport (fun i j => b (i,j))}

theorem unique_equal_of_no_surplus {R : Type*} [Fintype R] [Nonempty R] [Nonempty C]
    (A : R → C → ℝ) (hr : ¬ ColSurplus A) (hc : ¬ ColSurplus (dual A)) : UniqueEqualSupport A := by
  obtain ⟨v,p₀,q₀,hp₀,hq₀⟩ := exists_saddle A
  obtain ⟨p,hp⟩ := exists_row_vertex ⟨p₀,hp₀⟩
  obtain ⟨q,hq⟩ := exists_col_vertex ⟨q₀,hq₀⟩
  have r : (tightRows A v q).card ≤ (support q).card :=
    le_of_not_gt (fun h => hr ⟨v,p,q,hp.1,hq,h⟩)
  have c : (tightCols A v p).card ≤ (support p).card := by
    apply le_of_not_gt
    intro h
    apply hc
    refine ⟨-v,q,p,⟨hq.1.1,fun i => ?_⟩,?_,?_⟩
    · simpa [colPay,rowPay,dual,mul_comm,Finset.sum_neg_distrib] using neg_le_neg (hq.1.2 i)
    · simpa only [IsVertex,colOptimalAt_dual] using hp
    · simpa only [tightRows_dual] using h
  obtain ⟨h₁,h₂⟩ := complementary_slackness hp.1 hq.1
  have l₁ := Finset.card_le_card h₁
  have l₂ := Finset.card_le_card h₂
  exact ⟨v,(unique_of_simple_vertices hp hq (by omega) (by omega)).1,p,q,hp.1,hq.1,by omega⟩

theorem iid_atomless_unique_equal_support {R C : Type*} [Fintype R] [Fintype C]
    [Nonempty R] [Nonempty C] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    ∀ᵐ z ∂Measure.pi (fun _ : R × C => μ), UniqueEqualSupport (fun i j => z (i,j)) := by
  filter_upwards [ae_affineGeneralPosition μ (Function.Embedding.refl (R × C)),
    ae_affineGeneralPosition μ (Equiv.prodComm C R).toEmbedding] with z hA hT
  apply unique_equal_of_no_surplus
  · rintro ⟨v,p,q,hp,hq,hs⟩
    exact (not_le_of_gt hs) (no_extra_ties_of_general_position hA hq.1.1 v)
  · rintro ⟨v,p,q,hp,hq,hs⟩
    exact (not_le_of_gt hs) (no_extra_ties_of_general_position (affineGeneralPosition_neg hT) hq.1.1 v)

theorem unequal_or_nonunique_surplus_or_dual {R : Type*} [Fintype R] [Nonempty R] [Nonempty C]
    (A : R → C → ℝ) (h : ¬ UniqueEqualSupport A) : ColSurplus A ∨ ColSurplus (dual A) :=
  Classical.or_iff_not_imp_left.mpr fun hr =>
    Classical.byContradiction fun hc => h (unique_equal_of_no_surplus A hr hc)

theorem nonunique_surplus_or_dual {R : Type*} [Fintype R] [Nonempty R] [Nonempty C]
    (A : R → C → ℝ) (h : ¬ ∃ v, BothUniqueAt A v) : ColSurplus A ∨ ColSurplus (dual A) :=
  unequal_or_nonunique_surplus_or_dual A (fun ⟨v,hv,_⟩ => h ⟨v,hv⟩)

theorem badBoards_subset_badSupportBoards (n : ℕ) : badBoards n ⊆ badSupportBoards n :=
  fun _ h ⟨v,hv,_⟩ => h ⟨v,hv⟩

/-- Independence and central symmetry give the negative-transpose the same
law. This bounds the actual flat iid board event by twice the row-view
surplus probability, even without using Borel measurability of that event. -/
theorem iid_bad_support_le_double_surplus (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+1) × Fin (n+1) => μ)) (badSupportBoards (n+1)) ≤
      2 * (iidColumns μ (n+1)) {A | ColSurplus A} := by
  let ν := iidColumns μ (n+1)
  let row := Measure.pi fun _ : Fin (n+1) => μ
  have hn : MeasurePreserving (fun b : Fin (n+1) → Fin (n+1) → ℝ => fun i j => -b i j) ν ν :=
    BandLaw.preserve_coordinates row _ (fun _ =>
      BandLaw.preserve_coordinates μ _ (fun _ => sym))
  have hd : MeasurePreserving (dual (R := Fin (n+1)) (C := Fin (n+1))) ν ν :=
    hn.comp (iidColumns_transpose μ (n+1))
  let E : Set (Fin (n+1) → Fin (n+1) → ℝ) := {A | ColSurplus A}
  have hv := (iidColumns_flatten μ (n+1)).measure_preimage_equiv (badSupportBoards (n+1))
  rw [← hv]
  calc
    _ ≤ ν (E ∪ dual ⁻¹' E) := measure_mono (fun A h => unequal_or_nonunique_surplus_or_dual A h)
    _ ≤ ν E + ν (dual ⁻¹' E) := measure_union_le _ _
    _ ≤ ν E + ν E := add_le_add_left (hd.measure_preimage_le E) _
    _ = _ := (two_mul _).symm

theorem iid_bad_le_double_surplus (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+1) × Fin (n+1) => μ)) (badBoards (n+1)) ≤
      2 * (iidColumns μ (n+1)) {A | ColSurplus A} :=
  (measure_mono (badBoards_subset_badSupportBoards _)).trans (iid_bad_support_le_double_surplus μ sym n)

abbrev BasisMasks (R C : Type*) := Finset R × Finset C

noncomputable def pack {R : Type*} (K : BasisMasks R C) (A : R → C → ℝ) :
    (C → ℝ) × ℝ := by
  classical
  exact if h : K.1.card = K.2.card then
    let z := coreCandidate (coreOrder K.1 K.2 h) (fun x => A x.1 x.2)
    (fun j => if hj : j ∈ K.2 then z (some ⟨j,hj⟩) else 0, z none)
  else 0

omit [Fintype C] in
theorem pack_eq {R : Type*} (K : BasisMasks R C) {A B : R → C → ℝ}
    (hh : ∀ i ∈ K.1, ∀ j ∈ K.2, A i j = B i j) : pack K A = pack K B := by
  classical
  have h : (fun x : K.1 × K.2 => A x.1 x.2) = fun x => B x.1 x.2 := by
    funext x
    exact hh _ x.1.property _ x.2.property
  simp [pack, h]

omit [Fintype C] in
theorem pack_meas {R D : Type*} [MeasurableSpace D] (K : BasisMasks R C)
    (F : D → R → C → ℝ) (hF : ∀ i j, Measurable fun d => F d i j) :
    Measurable (fun d => pack K (F d)) := by
  classical
  by_cases h : K.1.card = K.2.card
  · let e := coreOrder K.1 K.2 h
    let z := fun d => coreCandidate e (fun x => F d x.1 x.2)
    have hz : Measurable z := (coreCandidate_measurable e).comp
      (measurable_pi_iff.mpr (fun j => hF j.1 j.2))
    simp only [pack, dif_pos h]
    apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro j
      by_cases hj : j ∈ K.2
      · simpa only [dif_pos hj] using (measurable_pi_apply (some ⟨j,hj⟩)).comp hz
      · simp only [dif_neg hj]
        exact measurable_const
    · exact (measurable_pi_apply none).comp hz
  · simp only [pack, dif_neg h]
    exact measurable_const

def omitRow {W : Type*} (i : Fin (n+1)) (A : Fin (n+1) → W) : Fin n → W :=
  fun j => A (i.succAbove j)

private noncomputable def restore (i : Fin (n+1)) (d : Fin n → C → ℝ) : Fin (n+1) → C → ℝ :=
  i.insertNth (α := fun _ => C → ℝ) 0 d

omit [Fintype C] in
private theorem restore_meas (i k : Fin (n+1)) (j : C) :
    Measurable fun d => restore i d k j := by
  by_cases hk : k = i
  · subst k
    simp [restore, Fin.insertNth_apply_same]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa only [restore, Fin.insertNth_apply_succAbove] using
      (measurable_pi_apply j).comp (measurable_pi_apply l)

omit [Fintype C] in
private theorem restored_eq (i k : Fin (n+1)) (A : Fin (n+1) → C → ℝ) (hk : k ≠ i) :
    restore i (omitRow i A) k = A k := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
  exact Fin.insertNth_apply_succAbove _ _ _ _

/-- Expected number of exact extra ties after enumerating only a deleted-data
list. The hypotheses on original optimizers require localization of the two
masks and small point concentration. The event on the left is defined by the
actual original game, not by a candidate list. Row laws may be discrete. -/
theorem iid_col_surplus_bound (ν : Measure (C → ℝ)) [IsProbabilityMeasure ν]
    (pool : Fin (n+1) → (Fin n → C → ℝ) → Finset (BasisMasks (Fin (n+1)) C))
    (hmPool : ∀ i k, MeasurableSet {d | k ∈ pool i d})
    (L : ℕ) (hL : ∀ i d, (pool i d).card ≤ L)
    (p₀ : ℝ≥0∞) (exc : Set (Fin (n+1) → C → ℝ))
    (localize : ∀ A ∉ exc, ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
      ∀ I ⊆ tightRows A v q, I.card = (support q).card →
      ∀ i ∈ tightRows A v q, i ∉ I → (I,support q) ∈ pool i (omitRow i A))
    (small : ∀ A ∉ exc, ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
      ν {r | rowDot r q = v} ≤ p₀) :
    (Measure.pi fun _ : Fin (n+1) => ν) {A | ColSurplus A} ≤
      (Measure.pi fun _ : Fin (n+1) => ν) exc + (n+1 : ℕ) * (L * p₀) := by
  classical
  let D := Fin n → C → ℝ
  let K := BasisMasks (Fin (n+1)) C
  let raw (i : Fin (n+1)) (k : K) : Set (D × (C → ℝ)) :=
    {z | rowDot z.2 (pack k (restore i z.1)).1 = (pack k (restore i z.1)).2}
  have hraw (i : Fin (n+1)) (k : K) : MeasurableSet (raw i k) := by
    have hp := (pack_meas k (restore i) (restore_meas i)).comp
      (measurable_fst : Measurable (@Prod.fst D (C → ℝ)))
    apply measurableSet_eq_fun _ hp.snd
    apply Finset.measurable_sum
    intro j _
    exact ((measurable_pi_apply j).comp measurable_snd).mul ((measurable_pi_apply j).comp hp.fst)
  let hit (i : Fin (n+1)) : Set (D × (C → ℝ)) := ⋃ k : K,
    ({z | k ∈ pool i z.1} ∩ {z | ν (Prod.mk z.1 ⁻¹' raw i k) ≤ p₀}) ∩ raw i k
  have hhit (i : Fin (n+1)) : MeasurableSet (hit i) := by
    apply MeasurableSet.iUnion
    intro k
    exact (((hmPool i k).preimage measurable_fst).inter (measurableSet_le
      ((measurable_measure_prodMk_left (hraw i k)).comp measurable_fst) measurable_const)).inter
      (hraw i k)
  have hfiber (i : Fin (n+1)) (d : D) : ν (Prod.mk d ⁻¹' hit i) ≤ L*p₀ := by
    let E (k : K) := if ν (Prod.mk d ⁻¹' raw i k) ≤ p₀ then Prod.mk d ⁻¹' raw i k else ∅
    have hE (k : K) : ν (E k) ≤ p₀ := by
      dsimp [E]
      split_ifs with h
      · exact h
      · simp
    calc
      _ ≤ ν (⋃ k ∈ pool i d, E k) := by
        apply measure_mono
        intro r hr
        obtain ⟨k, ⟨hpool,hp⟩, hh⟩ := Set.mem_iUnion.mp hr
        apply Set.mem_iUnion₂.mpr ⟨k, hpool, ?_⟩
        change ν (Prod.mk d ⁻¹' raw i k) ≤ p₀ at hp
        simpa only [E, if_pos hp] using hh
      _ ≤ ∑ k ∈ pool i d, ν (E k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ pool i d, p₀ := Finset.sum_le_sum fun k _ => hE k
      _ ≤ L*p₀ := by simpa using mul_le_mul_right' (Nat.cast_le.mpr (hL i d) : _ ≤ (L : ℝ≥0∞)) p₀
  apply iid_deletion_list_bound ν id hit hhit _ hfiber _ exc
  intro A hbad
  by_cases he : A ∈ exc
  · exact Or.inl he
  obtain ⟨v, p, q, hp, hq, hsurp⟩ := hbad
  obtain ⟨I, hc, hI, hfind⟩ := optimal_vertex_is_candidate hp hq
  have hn : ¬ tightRows A v q ⊆ I := fun h => by
    have := Finset.card_le_card h
    omega
  obtain ⟨i, hi, hiI⟩ := Finset.not_subset.mp hn
  let k : K := (I,support q)
  let d := omitRow i A
  have hpack : pack k (restore i d) = (q,v) := by
    rw [pack_eq k (B := A) (fun a ha j _ => congrFun (restored_eq i a A
      (fun eq => hiI (eq ▸ ha))) j)]
    simp only [pack, k, dif_pos hc, hfind, Option.elim_some, Option.elim_none, Prod.mk.injEq,
      and_true]
    funext j
    split_ifs with hj
    · rfl
    · apply le_antisymm (hq.1.1.1 j)
      exact le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hset : Prod.mk d ⁻¹' raw i k = {r | rowDot r q = v} := by
    ext r
    change (rowDot r (pack k (restore i d)).1 = (pack k (restore i d)).2) ↔ _
    rw [hpack]
    rfl
  apply Or.inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)
  change (d, A i) ∈ hit i
  refine Set.mem_iUnion.mpr ⟨k, ⟨localize A he v p q hp hq I hI hc i hi hiI, ?_⟩, ?_⟩
  · change ν (Prod.mk d ⁻¹' raw i k) ≤ p₀
    rw [hset]
    exact small A he v p q hp hq
  · change rowDot (A i) (pack k (restore i d)).1 = (pack k (restore i d)).2
    rw [hpack]
    exact (Finset.mem_filter.mp hi).2

private theorem maskBall_le_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (center : Finset ι)
    (r : ℕ) : (maskBall center r).card ≤ (maskBall (∅ : Finset ι) r).card := by
  apply Finset.card_le_card_of_injOn (fun J => J ∆ center)
  · intro J hJ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((J ∆ center) ∆ ⊥).card ≤ r
    rw [symmDiff_bot]
    exact (Finset.mem_filter.mp hJ).2
  · intro J _ J' _ hh
    simpa using congrArg (fun z => z ∆ center) hh

private theorem missing_of_midpoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w w' : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {a b η t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (d : ℕ) (budget : 8*η < a * (d+1) * t^2)
    (h₁ : a * ∑ j, (w j)^2 ≤ b+η) (h₂ : a * ∑ j, (w' j)^2 ≤ b+η)
    (h₃ : b-η ≤ a * ∑ j, ((w j + w' j)/2)^2) :
    (largeLabels w' t \ support w).card ≤ d := by
  let k := (largeLabels w' t \ support w).card
  have hcost := mul_le_mul_of_nonneg_left (missing_labels_cost w w' hw ht) ha
  have hump := midpoint_localization w w' h₁ h₂ h₃
  by_contra! bad
  have hk : (d:ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt bad
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) (sq_nonneg t)
  change a * (k*t^2) ≤ _ at hcost
  rw [← mul_assoc] at hcost
  exact (not_lt_of_ge ((hh.trans hcost).trans hump)) budget

private theorem inMaskBall_of_missing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S L : Finset ι) {u d g r : ℕ} (hr : u + 2*(d+g) ≤ r)
    (hg : S.card ≤ L.card + u) (md : (L \ S).card ≤ d+g) : S ∈ maskBall L r := by
  have he := support_difference_of_missing S L u (d+g) hg md
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact (Finset.card_union_le (S \ L) (L \ S)).trans (he.trans hr)

/-- From three norm bounds on each side and ordinary support/tie counts to
membership of the actual row basis and column support in the two mask balls.
The nonzero entries in an optimizer may be arbitrarily small. -/
theorem masks_from_midpoint_and_counts {R : Type*} [Fintype R] [DecidableEq R] [DecidableEq C]
    {A : R → C → ℝ} {v : ℝ} {p p' : R → ℝ} {q q' : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) {I : Finset R}
    (hI : I ⊆ tightRows A v q) (hcard : I.card = (support q).card)
    {a b η t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {d u g r : ℕ}
    (budget : 8*η < a * (d+1) * t^2) (hr : u + 2*(d+g) ≤ r)
    (hp₁ : a * ∑ j, (p j)^2 ≤ b+η) (hp₂ : a * ∑ j, (p' j)^2 ≤ b+η)
    (hp₃ : b-η ≤ a * ∑ j, ((p j+p' j)/2)^2)
    (hq₁ : a * ∑ j, (q j)^2 ≤ b+η) (hq₂ : a * ∑ j, (q' j)^2 ≤ b+η)
    (hq₃ : b-η ≤ a * ∑ j, ((q j+q' j)/2)^2)
    (hsize₁ : (support q).card ≤ (largeLabels p' t).card + u)
    (hsize₂ : (support q).card ≤ (largeLabels q' t).card + u)
    (hgap : (tightRows A v q).card ≤ (support q).card + g) :
    I ∈ maskBall (largeLabels p' t) r ∧ support q ∈ maskBall (largeLabels q' t) r := by
  have mp := missing_of_midpoint p p' hp.1.1 ha ht d budget hp₁ hp₂ hp₃
  have mq := missing_of_midpoint q q' hq.1.1 ha ht d budget hq₁ hq₂ hq₃
  have hsub := (complementary_slackness hp hq).1
  have drop := Finset.card_sdiff_add_card_eq_card hI
  have mi : (largeLabels p' t \ I).card ≤ d+g := by
    have hh : largeLabels p' t \ I ⊆
        (largeLabels p' t \ support p) ∪ (tightRows A v q \ I) := by
      intro j hj
      obtain ⟨hl, hi⟩ := Finset.mem_sdiff.mp hj
      by_cases h : j ∈ support p
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsub h,hi⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl,h⟩)
    have he := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    omega
  constructor
  · apply inMaskBall_of_missing I (largeLabels p' t) hr _ mi
    rw [hcard]
    exact hsize₁
  · exact inMaskBall_of_missing (support q) (largeLabels q' t) hr hsize₂
      (mq.trans (Nat.le_add_right _ _))

/-- Two data-dependent Hamming balls suffice to control all true bases on the
exception's complement. Their radii can be chosen for any positive entropy
budget, and the final event is the actual optimal-vertex surplus. -/
theorem iid_col_hamming_bound (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ {n r : ℕ} (_hr : (r : ℝ) ≤ δ * (n+1))
    (ν : Measure (Fin (n+1) → ℝ)) [IsProbabilityMeasure ν]
    (center : Fin (n+1) → (Fin n → Fin (n+1) → ℝ) → BasisMasks (Fin (n+1)) (Fin (n+1)))
    (_meas : ∀ i (k : BasisMasks (Fin (n+1)) (Fin (n+1))), MeasurableSet {d |
      k.1 ∈ maskBall (center i d).1 r ∧ k.2 ∈ maskBall (center i d).2 r})
    (p₀ : ℝ≥0∞) (exc : Set (Fin (n+1) → Fin (n+1) → ℝ))
    (_localize : ∀ A ∉ exc, ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
      ∀ I ⊆ tightRows A v q, I.card = (support q).card →
      ∀ i ∈ tightRows A v q, i ∉ I →
      I ∈ maskBall (center i (omitRow i A)).1 r ∧
      support q ∈ maskBall (center i (omitRow i A)).2 r)
    (_small : ∀ A ∉ exc, ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
      ν {x | rowDot x q = v} ≤ p₀),
    (Measure.pi fun _ : Fin (n+1) => ν) {A | ColSurplus A} ≤
      (Measure.pi fun _ : Fin (n+1) => ν) exc +
        (n + 1 : ℕ) * (ENNReal.ofReal (Real.exp (ρ * (n+1))) * p₀) := by
  classical
  obtain ⟨δ,hδ,Hδ⟩ := small_entropy (ρ/2) (half_pos hρ)
  refine ⟨δ,hδ,?_⟩
  intro n r hr ν inst center hm p₀ exc hl hs
  let P := fun i d => (maskBall (center i d).1 r) ×ˢ (maskBall (center i d).2 r)
  let B := (maskBall (∅ : Finset (Fin (n+1))) r).card
  have hB : (B : ℝ) ≤ Real.exp (ρ / 2 * (n + 1)) := by
    simpa using Hδ (n+1) r ∅ (by simpa using hr)
  have hh := iid_col_surplus_bound ν P (fun i k => by
    simpa only [P, Finset.mem_product] using hm i k) (B*B) (fun i d => by
      rw [show (P i d).card = _ from Finset.card_product _ _]
      exact Nat.mul_le_mul (maskBall_le_empty _ _) (maskBall_le_empty _ _)) p₀ exc
    (fun A h v p q hp hq I hI hcard i hi ha => Finset.mem_product.mpr
      (hl A h v p q hp hq I hI hcard i hi ha)) hs
  apply hh.trans
  gcongr
  have hbb := mul_le_mul hB hB (Nat.cast_nonneg B) (Real.exp_pos _).le
  rw [← Real.exp_add, show ρ / 2 * ((n:ℝ)+1) + ρ / 2 * (n+1) = ρ*(n+1) by ring] at hbb
  simpa only [Nat.cast_mul, ENNReal.ofReal_mul (Nat.cast_nonneg B), ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal hbb

/-- The two analytical inputs at a single dimension. Localization is about
actual basis masks relative to the deleted data; point concentration is
about an independent row against an actual optimal probability vector. -/
structure AtomicInputs (μ : Measure ℝ) (n : ℕ) (δ C₀ c₀ C₁ rate : ℝ) where
  radius : ℕ
  radius_le : (radius : ℝ) ≤ δ * (n+1)
  center : Fin (n+1) → (Fin n → Fin (n+1) → ℝ) → BasisMasks (Fin (n+1)) (Fin (n+1))
  center_meas : ∀ i (k : BasisMasks (Fin (n+1)) (Fin (n+1))), MeasurableSet {d |
    k.1 ∈ maskBall (center i d).1 radius ∧ k.2 ∈ maskBall (center i d).2 radius}
  exception : Set (Fin (n+1) → Fin (n+1) → ℝ)
  exception_le : iidColumns μ (n+1) exception ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * (n+1)))
  localized : ∀ A ∉ exception, ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
    ∀ I ⊆ tightRows A v q, I.card = (support q).card → ∀ i ∈ tightRows A v q, i ∉ I →
    I ∈ maskBall (center i (omitRow i A)).1 radius ∧
    support q ∈ maskBall (center i (omitRow i A)).2 radius
  point_le : ∀ A ∉ exception, ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
    (Measure.pi fun _ : Fin (n+1) => μ) {x | rowDot x q = v} ≤
      ENNReal.ofReal (C₁ * Real.exp (-rate * (n+1)))

/-- The exponential bound for the concrete iid event from quantified
localization and point concentration, with the entropy chosen *after* the
law-specific concentration exponent. -/
theorem iid_atomic_equal_support_exponential_of_inputs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (rate : ℝ) (hRate : 0 < rate)
    (input : ∀ δ > 0, ∃ C₀ > 0, ∃ c₀ > 0, ∃ C₁ > 0,
      ∀ n, Nonempty (AtomicInputs μ n δ C₀ c₀ C₁ rate)) :
    ∃ c > 0, ∃ C' > 0, ∀ n : ℕ, 0 < n →
      ((Measure.pi fun _ : Fin n × Fin n => μ) (badSupportBoards n)).toReal ≤ C' * Real.exp (-c*n) := by
  let ρ := rate/2
  have hρ : 0 < ρ := half_pos hRate
  obtain ⟨δ,hδ,H⟩ := iid_col_hamming_bound ρ hρ
  obtain ⟨C₀,hC₀,c₀,hc₀,C₁,hC₁,IH⟩ := input δ hδ
  let F (n : ℕ) := if n = 0 then 0 else
    ((Measure.pi fun _ : Fin n × Fin n => μ) (badSupportBoards n)).toReal
  have h : ∃ c > 0, ∃ C' > 0, ∀ n : ℕ, F n ≤ C' * Real.exp (-c*n) := by
    apply exponential_conclusion F (2*C₀) C₁ c₀ ρ rate (by positivity) hC₁ hc₀ (by dsimp [ρ]; linarith)
    intro n
    cases n with
    | zero => simp [F]; positivity
    | succ k =>
      obtain ⟨S⟩ := IH k
      let t : ℝ := (k+1 : ℕ)
      let a := C₀ * Real.exp (-c₀*t)
      let E := Real.exp (ρ*t)
      let B := C₁ * Real.exp (-rate*t)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hE : 0 ≤ E := (Real.exp_pos _).le
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have ht : 0 ≤ t := Nat.cast_nonneg _
      have hcol := H S.radius_le (Measure.pi fun _ : Fin (k+1) => μ) S.center S.center_meas
        (ENNReal.ofReal B) S.exception S.localized (by simpa [B,t] using S.point_le)
      have hexc : iidColumns μ (k+1) S.exception ≤ ENNReal.ofReal a := by simpa [a,t] using S.exception_le
      have hbad := (iid_bad_support_le_double_surplus μ sym k).trans
        (mul_le_mul_left' (hcol.trans (add_le_add_right hexc _)) 2)
      have hf : F (k+1) ≤ 2*(a+t*(E*B)) := by
        simp only [F, Nat.succ_ne_zero, ↓reduceIte]
        apply ENNReal.toReal_le_of_le_ofReal (by positivity)
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ENNReal.ofReal_add ha (mul_nonneg ht (mul_nonneg hE hB)),
          ENNReal.ofReal_mul ht, ENNReal.ofReal_mul hE]
        rw [show ENNReal.ofReal t = ((k+1:ℕ) : ℝ≥0∞) from ENNReal.ofReal_natCast _]
        simpa [t,E,B] using hbad
      apply hf.trans
      change 2*(a+t*(E*B)) ≤ 2*C₀*Real.exp (-c₀*t) + 2*C₁*(t*Real.exp (-(rate-ρ)*t))
      dsimp [a,E,B]
      rw [show -(rate-ρ)*t = ρ*t + -rate*t by ring, Real.exp_add]
      exact le_of_eq (by ring)
  obtain ⟨c,hc,C',hC,Hn⟩ := h
  exact ⟨c,hc,C',hC,fun n hn => by simpa [F,hn.ne'] using Hn n⟩

theorem iid_atomic_exponential_of_inputs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (rate : ℝ) (hRate : 0 < rate)
    (input : ∀ δ > 0, ∃ C₀ > 0, ∃ c₀ > 0, ∃ C₁ > 0,
      ∀ n, Nonempty (AtomicInputs μ n δ C₀ c₀ C₁ rate)) :
    ∃ c > 0, ∃ C' > 0, ∀ n : ℕ, 0 < n →
      ((Measure.pi fun _ : Fin n × Fin n => μ) (badBoards n)).toReal ≤ C' * Real.exp (-c*n) := by
  obtain ⟨c,hc,C',hC,H⟩ := iid_atomic_equal_support_exponential_of_inputs μ sym rate hRate input
  exact ⟨c,hc,C',hC,fun n hn =>
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (badBoards_subset_badSupportBoards n))).trans
      (H n hn)⟩

/-- Two-sided exponential scale for every atom of the fixed law, under the
same analytical hypotheses as the upper bound. The lower bound uses only
the constant cross construction, independently of all analytical inputs. -/
theorem iid_atomic_two_sided_of_inputs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (rate : ℝ) (hRate : 0 < rate)
    (input : ∀ δ > 0, ∃ C₀ > 0, ∃ c₀ > 0, ∃ C₁ > 0,
      ∀ n, Nonempty (AtomicInputs μ n δ C₀ c₀ C₁ rate))
    (a : ℝ) (atom : 0 < μ ({a} : Set ℝ)) :
    ∃ b > 0, ∃ c > 0, ∃ C' > 0, ∀ n : ℕ, 2 ≤ n →
      let f := ((Measure.pi fun _ : Fin n × Fin n => μ) (badBoards n)).toReal
      Real.exp (-b*n) ≤ f ∧ f ≤ C' * Real.exp (-c*n) := by
  let r := (μ ({a} : Set ℝ)).toReal
  have hr : 0 < r := ENNReal.toReal_pos atom.ne' (measure_ne_top _ _)
  have hr1 : r ≤ 1 := by
    simpa [r] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) (prob_le_one (s := ({a}:Set ℝ)))
  obtain ⟨c,hc,C',hC,hupper⟩ := iid_atomic_exponential_of_inputs μ sym rate hRate input
  have hlog := Real.log_nonpos hr.le hr1
  refine ⟨1-3*Real.log r,by linarith,c,hc,C',hC,?_⟩
  intro n hn
  refine ⟨?_, hupper n (by omega)⟩
  have hl := ENNReal.toReal_mono (measure_ne_top _ _) (iid_cross_lower μ a hn)
  rw [ENNReal.toReal_pow] at hl
  calc
    _ ≤ Real.exp ((3*n:ℕ)*Real.log r) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    _ = r^(3*n) := by rw [Real.exp_nat_mul, Real.exp_log hr]
    _ ≤ r^(3*n-2) := pow_le_pow_of_le_one hr.le hr1 (Nat.sub_le _ _)
    _ ≤ _ := hl

end GameUniqueness
