import MatrixGames.MeasurableSaddleSelectors
import MatrixGames.AtomlessGeneralPosition
import MatrixGames.BinomialSingularityTransform

/-! Actual labelled support of an atomless iid game, on the original matrix law. -/
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace GameUniqueness.ActualSupport
open SupportLaw Selector

variable {R C U V : Type*} [Fintype R] [Fintype C] [Fintype U] [Fintype V]

abbrev Board (I J : Type*) := I → J → ℝ
abbrev Statistic (R C : Type*) := Board R C × (R → ℝ) × (C → ℝ) × ℝ
abbrev Base (R C U V : Type*) := Board R C × (Board U C × Board V R)
abbrev Sample (R C U V : Type*) := Base R C U V × Board U V

abbrev labels (I J : Type*) [Fintype I] : Finset (I ⊕ J) :=
  Finset.univ.map Function.Embedding.inl

private theorem positive_labels {I J : Type*} [Fintype I] [Fintype J] (x : I ⊕ J → ℝ) :
    support x = labels I J ↔ (∀ i, 0 < x (.inl i)) ∧ ∀ j, ¬ 0 < x (.inr j) := by
  classical
  simp only [Finset.ext_iff,support,labels,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_map, Function.Embedding.inl_apply]
  constructor
  · intro h
    exact ⟨fun i => (h _).mpr ⟨i,rfl⟩,fun j hj => by simpa using (h _).mp hj⟩
  · rintro ⟨h,k⟩ (i|j) <;> simp [h,k]

private theorem unpad {I J : Type*} [Fintype I] [Fintype J] {x : I ⊕ J → ℝ}
    (hx : IsStrategy x) (hs : support x = labels I J) :
    x = pad (fun i => x (.inl i)) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr j => exact le_antisymm (le_of_not_gt (((positive_labels x).mp hs).2 j)) (hx.1 _)

private theorem core_strategy {I J : Type*} [Fintype I] [Fintype J] {x : I → ℝ}
    (h : IsStrategy (pad (S := J) x)) : IsStrategy x :=
  ⟨fun i => h.1 (.inl i),by simpa [pad,Fintype.sum_sum_type] using h.2⟩

private theorem toCore {A : Board R C} {a : Board U C} {b : Board V R} {d : Board U V}
    {w : ℝ} {x : R → ℝ} {y : C → ℝ}
    (hx : RowOptimalAt (board A a b d) w (pad x))
    (hy : ColOptimalAt (board A a b d) w (pad y)) :
    RowOptimalAt A w x ∧ ColOptimalAt A w y :=
  ⟨⟨core_strategy hx.1,fun j => by simpa [board,colPay,pad,Fintype.sum_sum_type] using hx.2 (.inl j)⟩,
   ⟨core_strategy hy.1,fun i => by simpa [board,rowPay,pad,Fintype.sum_sum_type] using hy.2 (.inl i)⟩⟩

noncomputable def rawMark (B : Board (R ⊕ U) (C ⊕ V)) : Statistic R C :=
  (fun i j => B (.inl i) (.inl j), fun i => p B (.inl i), fun j => q B (.inl j), v B)

noncomputable def coreMark (A : Board R C) : Statistic R C := (A,p A,q A,v A)

def labelled (D : Set (Statistic R C)) : Set (Board (R ⊕ U) (C ⊕ V)) :=
  {B | support (p B) = labels R U ∧ support (q B) = labels C V ∧ rawMark B ∈ D}

def fullCore (D : Set (Statistic R C)) : Set (Board R C) :=
  {A | (∀ i, 0 < p A i) ∧ (∀ j, 0 < q A j) ∧ coreMark A ∈ D}

private theorem core_meas {D : Set (Statistic R C)} (hD : MeasurableSet D) : MeasurableSet (fullCore D) := by
  have hm : Measurable (coreMark (R := R) (C := C)) :=
    measurable_id.prodMk (measurable_p.prodMk (measurable_q.prodMk measurable_v))
  simp only [fullCore,setOf_and,setOf_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp measurable_p)).inter
    ((MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp measurable_q)).inter (hm hD))

theorem labelled_meas {D : Set (Statistic R C)} (hD : MeasurableSet D) :
    MeasurableSet (labelled (U := U) (V := V) D) := by
  have hm : Measurable (rawMark (R := R) (C := C) (U := U) (V := V)) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_)
      (Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_)
        (Measurable.prodMk (measurable_pi_iff.mpr fun j => ?_) measurable_v))
    · exact (measurable_pi_apply (Sum.inl j : C ⊕ V)).comp (measurable_pi_apply (Sum.inl i : R ⊕ U))
    · exact (measurable_pi_apply (Sum.inl i : R ⊕ U)).comp measurable_p
    · exact (measurable_pi_apply (Sum.inl j : C ⊕ V)).comp measurable_q
  exact (measurableSet_rowSupport _).inter ((measurableSet_colSupport _).inter (hm hD))

theorem labelled_iff [Nonempty R] [Nonempty C] (A : Board R C)
    (a : Board U C) (b : Board V R) (d : Board U V) (D : Set (Statistic R C))
    (hc : BothUniqueAt A (v A)) (hb : BothUniqueAt (board A a b d) (v (board A a b d))) :
    board A a b d ∈ labelled D ↔
      A ∈ fullCore D ∧ (∀ i, ∑ j, a i j * q A j ≤ v A) ∧ (∀ j, v A ≤ ∑ i, p A i * b j i) := by
  let B := board A a b d
  obtain ⟨hp,hq⟩ := optimal B
  constructor
  · rintro ⟨hs,ht,hm⟩
    have ex := unpad hp.1 hs
    have ey := unpad hq.1 ht
    let x := fun i : R => p B (.inl i)
    let y := fun i : C => q B (.inl i)
    have hp' : RowOptimalAt B (v B) (pad x) := ex ▸ hp
    have hq' : ColOptimalAt B (v B) (pad y) := ey ▸ hq
    obtain ⟨hx,hy⟩ := toCore hp' hq'
    have hv := saddle_value_unique hx hy (optimal A).1 (optimal A).2
    rw [hv] at hx hy
    have hxe := hc.1.unique hx (optimal A).1
    have hye := hc.2.unique hy (optimal A).2
    have hmark : rawMark B = coreMark A := by 
      change (A,x,y,v B) = (A,p A,q A,v A)
      rw [hxe,hye,hv]
    have hi := (positive_labels _).mp hs
    have hj := (positive_labels _).mp ht
    refine ⟨⟨fun i => ?_,fun j => ?_,hmark ▸ hm⟩,?_⟩
    · rw [← hxe]; exact hi.1 i
    · rw [← hye]; exact hj.1 j
    · rw [hxe,hv] at hp'
      rw [hye,hv] at hq'
      exact (extension_iff (optimal A).1 (optimal A).2 a b d).mp ⟨hp',hq'⟩
  · rintro ⟨⟨hx,hy,hD⟩,he⟩
    obtain ⟨hr,ht⟩ := (extension_iff (optimal A).1 (optimal A).2 a b d).mpr he
    have hv := saddle_value_unique hp hq hr ht
    rw [← hv] at hr ht
    have ex := hb.1.unique hp hr
    have ey := hb.2.unique hq ht
    change support (p B) = _ ∧ support (q B) = _ ∧ rawMark B ∈ D
    rw [ex,ey,positive_labels,positive_labels]
    refine ⟨⟨hx,fun _ => lt_irrefl 0⟩,⟨hy,fun _ => lt_irrefl 0⟩,?_⟩
    change (A,fun i => p B (.inl i),fun j => q B (.inl j),v B) ∈ D
    rw [ex,ey,hv]
    exact hD

noncomputable def iid (μ : Measure ℝ) (I J : Type*) [Fintype I] [Fintype J] :
    Measure (Board I J) := Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ))

instance iid_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (I J : Type*) [Fintype I] [Fintype J] : IsProbabilityMeasure (iid μ I J) := by
  dsimp [iid]
  letI : ∀ _i : I, IsProbabilityMeasure (Measure.pi fun _ : J => μ) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  exact Measure.pi.instIsProbabilityMeasure _

private def box {I J : Type*} (s : I → J → Set ℝ) : Set (Board I J) :=
  univ.pi fun i => univ.pi (s i)

private theorem box_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : R → C → Set ℝ) :
    iid μ R C (box s) = ∏ i, ∏ j, μ (s i j) := by
  simp [iid,box,Measure.pi_pi]

private def flatten (A : Board R C) : R × C → ℝ := fun ij => A ij.1 ij.2

private theorem iid_flatten (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (flatten (R := R) (C := C)) (iid μ R C) (Measure.pi fun _ : R × C => μ) := by
  have hm : Measurable (flatten (R := R) (C := C)) :=
    measurable_pi_iff.mpr fun ij => (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : flatten ⁻¹' univ.pi s = box (fun i j => s (i,j)) := by
    ext A
    simp [flatten,box,Set.mem_pi]
  rw [he,box_mass,Fintype.prod_prod_type]

private def asFlat (z : Sample R C U V) : (R ⊕ U) × (C ⊕ V) → ℝ :=
  flatten (board z.1.1 z.1.2.1 z.1.2.2 z.2)

private noncomputable def baseLaw (μ : Measure ℝ) : Measure (Base R C U V) :=
  (iid μ R C).prod ((iid μ U C).prod (iid μ V R))
noncomputable def blocksLaw (μ : Measure ℝ) : Measure (Sample R C U V) :=
  (baseLaw μ).prod (iid μ U V)

private theorem iid_blocks (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (asFlat (R := R) (C := C) (U := U) (V := V)) (blocksLaw μ)
      (Measure.pi fun _ : (R ⊕ U) × (C ⊕ V) => μ) := by
  have hm : Measurable (asFlat (R := R) (C := C) (U := U) (V := V)) := by
    apply measurable_pi_iff.mpr
    rintro ⟨(i|u),(j|v)⟩ <;> dsimp [asFlat,flatten,board] <;> fun_prop
  letI : IsProbabilityMeasure (blocksLaw (R := R) (C := C) (U := U) (V := V) μ) := by
    dsimp [blocksLaw,baseLaw]; infer_instance
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : asFlat ⁻¹' univ.pi s =
      ((box (fun i j => s (.inl i,.inl j))) ×ˢ
      (box (fun u j => s (.inr u,.inl j)) ×ˢ box (fun v i => s (.inl i,.inr v)))) ×ˢ
      box (fun u v => s (.inr u,.inr v)) := by
    ext z
    simp only [mem_preimage,mem_prod,box,Set.mem_pi,Set.mem_univ,forall_true_left,asFlat,flatten,
      Prod.forall,Sum.forall]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨⟨fun i => (h i).1,fun u => (k u).1,fun v i => (h i).2 v⟩,fun u => (k u).2⟩
    · rintro ⟨⟨h,k,l⟩,m⟩
      exact ⟨fun i => ⟨h i,fun v => l v i⟩,fun u => ⟨k u,m u⟩⟩
  rw [he]
  simp only [blocksLaw,baseLaw,Measure.prod_prod,box_mass,Fintype.prod_prod_type,Fintype.prod_sum_type,
    Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun v i => μ (s (Sum.inl i,Sum.inr v)))]
  ac_rfl

private theorem ae_board_unique (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    [Nonempty R] [Nonempty C] : ∀ᵐ A ∂iid μ R C, BothUniqueAt A (v A) := by
  have h := (iid_flatten (R := R) (C := C) μ).quasiMeasurePreserving.tendsto_ae
    (iid_atomless_unique_at_saddle (R := R) (C := C) μ)
  filter_upwards [h] with A hA
  exact hA _ ⟨p A,(optimal A).1⟩ ⟨q A,(optimal A).2⟩

def passes (D : Set (Statistic R C)) : Set (Base R C U V) :=
  {z | z.1 ∈ fullCore D ∧
    (∀ i, ∑ j, z.2.1 i j * q z.1 j ≤ v z.1) ∧ (∀ j, v z.1 ≤ ∑ i, p z.1 i * z.2.2 j i)}

/-- An actual support and mark of the selected full iid board, almost surely,
are exactly the full-support core mark and the two fresh-action tests. -/
theorem ae_labelled_iff [Nonempty R] [Nonempty C] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NoAtoms μ] (D : Set (Statistic R C)) :
    ∀ᵐ z : Sample R C U V ∂blocksLaw μ,
      board z.1.1 z.1.2.1 z.1.2.2 z.2 ∈ labelled D ↔ z.1 ∈ passes D := by
  have hB := (iid_blocks (R := R) (C := C) (U := U) (V := V) μ).quasiMeasurePreserving.tendsto_ae
    (iid_atomless_unique_at_saddle (R := R ⊕ U) (C := C ⊕ V) μ)
  have hC : ∀ᵐ z : Sample R C U V ∂blocksLaw μ, BothUniqueAt z.1.1 (v z.1.1) := by
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae (Measure.quasiMeasurePreserving_fst.tendsto_ae
      (ae_board_unique (R := R) (C := C) μ))
  filter_upwards [hC,hB] with z hc hb
  let B := board z.1.1 z.1.2.1 z.1.2.2 z.2
  exact labelled_iff _ _ _ _ D hc (hb (v B) ⟨p B,(optimal B).1⟩ ⟨q B,(optimal B).2⟩)

/-- Fixed-label support probability, including any Borel mark of the labelled
core entries, restricted actual strategies and value. The left side is the
original iid matrix law. The unused cross-block has been integrated out. -/
theorem iid_labelled_formula [Nonempty R] [Nonempty C] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NoAtoms μ] (D : Set (Statistic R C)) (hD : MeasurableSet D) :
    (Measure.pi fun _ : (R ⊕ U) × (C ⊕ V) => μ)
      {z | (fun i j => z (i,j)) ∈ labelled D} =
      ∫⁻ A in fullCore D, (F (Measure.pi fun _ : C => μ) A : ℝ≥0∞) ^ Fintype.card U *
        (G (Measure.pi fun _ : R => μ) A : ℝ≥0∞) ^ Fintype.card V ∂iid μ R C := by
  let H : Set ((R ⊕ U) × (C ⊕ V) → ℝ) := {z | (fun i j => z (i,j)) ∈ labelled D}
  have hm : MeasurableSet H := (labelled_meas hD).preimage (by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply (i,j))
  change (Measure.pi fun _ : (R ⊕ U) × (C ⊕ V) => μ) H = _
  rw [← (iid_blocks μ).measure_preimage hm.nullMeasurableSet]
  have he : asFlat ⁻¹' H =ᵐ[blocksLaw μ]
      (passes (U := U) (V := V) D) ×ˢ (univ : Set (Board U V)) := by
    filter_upwards [ae_labelled_iff (U := U) (V := V) μ D] with z hz
    change (_ ∈ labelled D) = (z.1 ∈ passes D ∧ z.2 ∈ (Set.univ : Set (Board U V)))
    exact propext (hz.trans (by simp))
  rw [measure_congr he,blocksLaw,Measure.prod_prod,measure_univ,mul_one]
  have e := Selector.marked_extension (U := U) (V := V) (iid μ R C) (Measure.pi fun _ : C => μ)
    (Measure.pi fun _ : R => μ) (fullCore D) (core_meas hD) (fun _ => 0)
  convert e using 2
  ext z
  exact and_congr_right' (extension_iff (optimal z.1).1 (optimal z.1).2 z.2.1 z.2.2 0).symm

def pulled {R' C' : Type*} (A : Board R C) (σ : R' ≃ R) (τ : C' ≃ C) :
    Board R' C' := fun i j => A (σ i) (τ j)

private theorem reindex_strategy {R' : Type*} [Fintype R'] {x : R → ℝ} (hx : IsStrategy x) (σ : R' ≃ R) :
    IsStrategy (x ∘ σ) :=
  ⟨fun i => hx.1 (σ i),(Equiv.sum_comp σ x).trans hx.2⟩

private theorem pulled_saddle {R' C' : Type*} [Fintype R'] [Fintype C'] [Nonempty R] [Nonempty C]
    (A : Board R C) (σ : R' ≃ R) (τ : C' ≃ C) :
    RowOptimalAt (pulled A σ τ) (v A) (p A ∘ σ) ∧ ColOptimalAt (pulled A σ τ) (v A) (q A ∘ τ) := by
  obtain ⟨hx,hy⟩ := optimal A
  refine ⟨⟨reindex_strategy hx.1 σ,fun j => ?_⟩,⟨reindex_strategy hy.1 τ,fun i => ?_⟩⟩
  · exact (hx.2 (τ j)).trans_eq (Equiv.sum_comp σ (fun i => p A i * A i (τ j))).symm
  · exact (Equiv.sum_comp τ (fun j => A (σ i) j * q A j)).le.trans (hy.2 (σ i))

private theorem perm_support {I : Type*} [Fintype I] {S T : Finset I}
    (h : S.card = T.card) : ∃ σ : Equiv.Perm I, ∀ i, σ i ∈ T ↔ i ∈ S := by
  classical
  let e : S ≃ T := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype,fun i => ⟨fun hi => ?_,fun hi => e.extendSubtype_mem i hi⟩⟩
  exact Classical.byContradiction fun hn => e.extendSubtype_not_mem i hn hi

private theorem pulled_support_eq {I : Type*} [Fintype I] {S T : Finset I} (σ : Equiv.Perm I)
    (h : ∀ i, σ i ∈ T ↔ i ∈ S) (x : I → ℝ) :
    support (x ∘ σ) = S ↔ support x = T := by
  classical
  simp only [Finset.ext_iff,support,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · intro hh j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact (hh i).trans (h i).symm
  · exact fun hh i => (hh (σ i)).trans (h i)

/-- The intrinsic mark used in the Poissonized law consists of the two fresh passing
probabilities and the game value. -/
abbrev Mark := ℝ≥0 × ℝ≥0 × ℝ

noncomputable def mark (μ : Measure ℝ) (A : Board R C) : Mark :=
  (F (Measure.pi fun _ : C => μ) A, G (Measure.pi fun _ : R => μ) A, v A)

theorem mark_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (mark (R := R) (C := C) μ) :=
  (measurable_F _).prodMk ((measurable_G _).prodMk measurable_v)

private noncomputable def project {I : Type*} [Fintype I] (μ : Measure ℝ)
    (x : I → ℝ) (S : Set ℝ) : ℝ≥0 :=
  ((Measure.pi fun _ : I => μ) {r | ∑ i, r i*x i ∈ S}).toNNReal

private theorem project_permute {I J : Type*} [Fintype I] [Fintype J] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : I → ℝ) (S : Set ℝ) (hS : MeasurableSet S) (σ : J ≃ I) :
    project μ (x ∘ σ) S = project μ x S := by
  have hm : MeasurableSet {r : J → ℝ | ∑ i, r i*(x ∘ σ) i ∈ S} :=
    hS.preimage (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _)
  have h := (TieRates.iid_restrict μ σ.toEmbedding).measure_preimage hm.nullMeasurableSet
  have he : (fun (r : I → ℝ) i => r (σ.toEmbedding i)) ⁻¹' {r | ∑ i, r i*(x ∘ σ) i ∈ S} =
      {r | ∑ i, r i*x i ∈ S} := by
    ext r
    change (∑ i, r (σ i)*x (σ i)) ∈ S ↔ _
    rw [Equiv.sum_comp σ (fun i => r i*x i)]
    rfl
  rw [he] at h
  exact congrArg ENNReal.toNNReal h.symm

private theorem project_pad {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : I → ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    project μ (pad (S := J) x) S = project μ x S := by
  have hm : MeasurableSet {r : I → ℝ | ∑ i, r i*x i ∈ S} :=
    hS.preimage (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _)
  have h := (TieRates.iid_restrict μ (Function.Embedding.inl (α := I) (β := J))).measure_preimage
    hm.nullMeasurableSet
  have he : {r : I ⊕ J → ℝ | ∑ i, r i*pad x i ∈ S} =
      (fun (r : I ⊕ J → ℝ) i => r (.inl i)) ⁻¹' {r | ∑ i, r i*x i ∈ S} := by
    ext r
    simp [Fintype.sum_sum_type,pad]
  unfold project
  rw [he]
  exact congrArg ENNReal.toNNReal h

private theorem mark_eq (μ : Measure ℝ) (A : Board R C) :
    mark μ A = (project μ (q A) (Iic (v A)),project μ (p A) (Ici (v A)),v A) := by
  simp [mark,project,F,G,mul_comm]

theorem ae_mark_invariance {R' C' : Type*} [Fintype R'] [Fintype C'] [Nonempty R'] [Nonempty C']
    [Nonempty R] [Nonempty C] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NoAtoms μ] (σ : R' ≃ R) (τ : C' ≃ C) :
    ∀ᵐ z ∂Measure.pi (fun _ : R × C => μ), let A := fun i j => z (i,j)
      let B := pulled A σ τ
      mark μ B = mark μ A ∧ p B = p A ∘ σ ∧ q B = q A ∘ τ := by
  have h := (TieRates.iid_restrict μ (σ.prodCongr τ).toEmbedding).quasiMeasurePreserving.tendsto_ae
    (iid_atomless_unique_at_saddle (R := R') (C := C') μ)
  filter_upwards [h] with z hz
  let A := fun i j => z (i,j)
  let B := pulled A σ τ
  obtain ⟨hr,hc⟩ := pulled_saddle A σ τ
  obtain ⟨hv,hp,hq⟩ := eq_of_unique (A := B) (hz (v A) ⟨_,hr⟩ ⟨_,hc⟩) hr hc
  refine ⟨?_,hp,hq⟩
  change mark μ B = mark μ A
  rw [mark_eq,mark_eq,hp,hq,hv,project_permute _ _ _ measurableSet_Iic,
    project_permute _ _ _ measurableSet_Ici]

private noncomputable def rawIntrinsic (μ : Measure ℝ) (z : Statistic R C) : Mark :=
  (project μ z.2.2.1 (Iic z.2.2.2),project μ z.2.1 (Ici z.2.2.2),z.2.2.2)

private theorem meas_rawIntrinsic (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (rawIntrinsic (R := R) (C := C) μ) := by
  let row : Set (Statistic R C × (C → ℝ)) :=
    {z | ∑ i, z.2 i * z.1.2.2.1 i ≤ z.1.2.2.2}
  let col : Set (Statistic R C × (R → ℝ)) :=
    {z | z.1.2.2.2 ≤ ∑ i, z.2 i * z.1.2.1 i}
  have hr : MeasurableSet row := measurableSet_le (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst.snd.snd.fst)) measurable_fst.snd.snd.snd
  have hc : MeasurableSet col := measurableSet_le measurable_fst.snd.snd.snd
    (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst.snd.fst))
  exact (measurable_measure_prodMk_left (ν := Measure.pi fun _ : C => μ) hr).ennreal_toNNReal.prodMk
    ((measurable_measure_prodMk_left (ν := Measure.pi fun _ : R => μ) hc).ennreal_toNNReal.prodMk
      measurable_snd.snd.snd)

def readBoard (z : R × C → ℝ) : Board R C := fun i j => z (i,j)

omit [Fintype R] [Fintype C] in
private theorem read_meas : Measurable (readBoard (R := R) (C := C)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)

private def cell (μ : Measure ℝ) (D : Set Mark) (S : Finset R) (T : Finset C) :
    Set (R × C → ℝ) := {z | mark μ (readBoard z) ∈ D ∧
      support (p (readBoard z)) = S ∧ support (q (readBoard z)) = T}

private theorem cell_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : Set Mark) (hd : MeasurableSet D)
    (S : Finset R) (T : Finset C) : MeasurableSet (cell μ D S T) :=
  (((mark_measurable μ) hd).inter ((measurableSet_rowSupport S).inter
    (measurableSet_colSupport T))).preimage read_meas

private theorem equal_cells [Nonempty R] [Nonempty C] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NoAtoms μ] (D : Set Mark) (hd : MeasurableSet D) (S S' : Finset R) (T T' : Finset C)
    (hs : S.card = S'.card) (ht : T.card = T'.card) :
    (Measure.pi fun _ : R × C => μ) (cell μ D S T) =
      (Measure.pi fun _ : R × C => μ) (cell μ D S' T') := by
  obtain ⟨σ,hσ⟩ := perm_support hs.symm
  obtain ⟨τ,hτ⟩ := perm_support ht.symm
  let f := fun (z : R × C → ℝ) ij => z ((σ.prodCongr τ).toEmbedding ij)
  have hf := TieRates.iid_restrict μ (σ.prodCongr τ).toEmbedding
  rw [← hf.measure_preimage (cell_meas μ D hd S' T').nullMeasurableSet]
  apply measure_congr
  filter_upwards [ae_mark_invariance μ σ τ] with z h
  change (z ∈ cell μ D S T) = (f z ∈ cell μ D S' T')
  apply propext
  let A := readBoard z
  let B := pulled A σ τ
  change mark μ B = mark μ A ∧ p B = _ ∧ q B = _ at h
  change (mark μ A ∈ D ∧ support (p A) = S ∧ support (q A) = T) ↔
    (mark μ B ∈ D ∧ support (p B) = S' ∧ support (q B) = T')
  rw [h.1,h.2.1,h.2.2,pulled_support_eq σ hσ,pulled_support_eq τ hτ]
  rfl

def markedCore (μ : Measure ℝ) (D : Set Mark) : Set (Board R C) :=
  {A | (∀ i, 0 < p A i) ∧ (∀ j, 0 < q A j) ∧ mark μ A ∈ D}

private theorem labelled_intrinsic [Nonempty R] [Nonempty C] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (D : Set Mark) :
    cell μ D (labels R U) (labels C V) =
      {z | readBoard z ∈ labelled ((rawIntrinsic (R := R) (C := C) μ) ⁻¹' D)} := by
  ext z
  let A := readBoard z
  change (mark μ A ∈ D ∧ support (p A) = labels R U ∧ support (q A) = labels C V) ↔
    (support (p A) = labels R U ∧ support (q A) = labels C V ∧ rawIntrinsic μ (rawMark A) ∈ D)
  have eq (hp : support (p A) = labels R U) (hq : support (q A) = labels C V) :
      mark μ A = rawIntrinsic μ (rawMark A) := by
    let x := fun i : R => p A (.inl i)
    let y := fun j : C => q A (.inl j)
    have hxp : p A = pad x := unpad (optimal A).1.1 hp
    have hyp : q A = pad y := unpad (optimal A).2.1 hq
    change mark μ A = (project μ y (Iic (v A)), project μ x (Ici (v A)), v A)
    rw [mark_eq,hxp,hyp,project_pad _ _ _ measurableSet_Iic,project_pad _ _ _ measurableSet_Ici]
  exact ⟨fun ⟨h,hr,hc⟩ => ⟨hr,hc,eq hr hc ▸ h⟩,fun ⟨hr,hc,h⟩ => ⟨(eq hr hc).symm ▸ h,hr,hc⟩⟩

/-- The marked support formula for the actual selected strategies in the
original atomless iid matrix. The two binomial factors count the possible
support labels. The mark jointly records F, G, and the value. -/
theorem iid_marked_support_formula [Nonempty R] [Nonempty C] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NoAtoms μ] (D : Set Mark) (hd : MeasurableSet D)
    (hcard : Fintype.card R = Fintype.card C) :
    (Measure.pi fun _ : (R ⊕ U) × (C ⊕ V) => μ)
      {z | let A := readBoard z
           mark μ A ∈ D ∧ K A = Fintype.card R ∧ colK A = Fintype.card R} =
      (Fintype.card (R ⊕ U)).choose (Fintype.card R) * (Fintype.card (C ⊕ V)).choose (Fintype.card R) *
      ∫⁻ A in markedCore μ D, (F (Measure.pi fun _ : C => μ) A : ℝ≥0∞) ^ Fintype.card U *
        (G (Measure.pi fun _ : R => μ) A : ℝ≥0∞) ^ Fintype.card V ∂iid μ R C := by
  let L := Measure.pi fun _ : (R ⊕ U) × (C ⊕ V) => μ
  let B := cell μ D (labels R U) (labels C V)
  have h := SupportLaw.count_support_labels L (fun z => support (p (readBoard z)))
    (fun z => support (q (readBoard z))) {z | mark μ (readBoard z) ∈ D}
    (Fintype.card R) (L B) (fun S T => cell_meas μ D hd S T) (fun S T hs ht =>
      equal_cells μ D hd S _ T _ (by simpa [labels] using hs) (by simpa [labels,hcard] using ht))
  apply h.trans
  congr 1
  change (Measure.pi _) (cell μ D (labels R U) (labels C V)) = _
  rw [labelled_intrinsic]
  have hfull : fullCore (rawIntrinsic μ ⁻¹' D) = markedCore (R := R) (C := C) μ D := by
    ext A
    change (_ ∧ _ ∧ rawIntrinsic μ (coreMark A) ∈ D) ↔ (_ ∧ _ ∧ mark μ A ∈ D)
    rw [mark_eq]; rfl
  rw [← hfull]
  exact iid_labelled_formula μ _ (meas_rawIntrinsic μ hd)

end GameUniqueness.ActualSupport
