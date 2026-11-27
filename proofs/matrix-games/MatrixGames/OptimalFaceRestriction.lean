import MatrixGames.OptimalFaceSigns
import MatrixGames.OptimalVertexBasis

/-! A vertex of the maximizing constraints bounds the dimension of the
entire opposite optimal face. Strict positive-value extension therefore
has a small conditional sign count. -/
namespace GameUniqueness.OptimalFaceSigns
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal Classical
variable {R C : Type*} [Fintype R] [Fintype C]

noncomputable def rowSpan (A : R → C → ℝ) (v : ℝ) : Submodule ℝ (R → ℝ) :=
  Submodule.span ℝ {p | RowOptimalAt A v p}

private theorem supported_sum (I : Finset R) (x : R → ℝ) (hx : ∀ i ∉ I, x i = 0) :
    ∑ i : I, x i = ∑ i, x i := by
  calc
    _ = ∑ i ∈ I, x i := by rw [←Finset.sum_attach I, Finset.attach_eq_univ]
    _ = _ := Finset.sum_subset (Finset.subset_univ I) fun i _ hi => hx i hi

private theorem transpose_injective {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (hc : Fintype.card I = Fintype.card J) (inj : Function.Injective M.mulVec) :
    Function.Injective M.transpose.mulVec := by
  have e := (Matrix.mulVec_injective_iff.mp inj).rank_matrix
  rw [Matrix.rank_transpose,Matrix.rank_eq_finrank_span_row] at e
  apply Matrix.mulVec_injective_iff.mpr
  change LinearIndependent ℝ M.row
  rw [linearIndependent_iff_card_eq_finrank_span]
  exact hc.trans e.symm

/-- If k positive probabilities in an optimal vertex tie t row
constraints, the span of *all* opposing optimal strategies has dimension
at most t−k+1. The extra scalar homogenizes the affine mass constraint. -/
theorem face_dimension {A : R → C → ℝ} {v : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : IsVertex (ColOptimalAt A v) q) :
    Module.finrank ℝ (rowSpan A v) ≤
      (tightRows A v q).card - (support q).card + 1 := by
  classical
  let T := tightRows A v q
  let J := support q
  obtain ⟨I,hI,he,hinj⟩ := optimal_vertex_square_basis hp hq
  let D := T \ I
  let K := rowSpan A v
  let mass : (R → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have mass_apply (x : R → ℝ) : mass x = ∑ i, x i := by simp [mass,LinearMap.sum_apply]
  let charge (j : C) : (R → ℝ) →ₗ[ℝ] ℝ := ∑ i, A i j • LinearMap.proj i
  have ca (j : C) (x : R → ℝ) : charge j x = colPay A x j := by
    simp [charge,LinearMap.sum_apply,colPay,mul_comm,smul_eq_mul]
  have zero_off (i : R) (hi : i ∉ T) : K ≤ LinearMap.ker (LinearMap.proj i) := by
    apply Submodule.span_le.mpr
    intro x hx
    have hh := (complementary_slackness hx hq.1).1
    have hxi : i ∉ support x := fun hxi => hi (hh hxi)
    change x i = 0
    exact le_antisymm (le_of_not_gt fun h => hxi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (hx.1.1 i)
  have tight (j : C) (hj : j ∈ J) : K ≤ LinearMap.ker (charge j-v • mass) := by
    apply Submodule.span_le.mpr
    intro x hx
    have hh := (Finset.mem_filter.mp ((complementary_slackness hx hq.1).2 hj)).2
    change charge j x - v * mass x = 0
    rw [ca,mass_apply,hx.1.2,hh,mul_one,sub_self]
  let f : K →ₗ[ℝ] (Option D → ℝ) :=
    LinearMap.pi (fun i => (i.elim mass (fun j => LinearMap.proj (j:R))).comp K.subtype)
  have fm (x : K) : f x none = mass x := rfl
  have fd (x : K) (i : D) : f x (some i) = x.val i := rfl
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x h
    have h0 : f x = 0 := h
    have hm : mass x = 0 := (fm x).symm.trans (congrFun h0 none)
    have ho (i : R) (hi : i ∉ I) : x.val i = 0 := by
      by_cases ht : i ∈ T
      · let z : D := ⟨i,Finset.mem_sdiff.mpr ⟨ht,hi⟩⟩
        exact (fd x z).symm.trans (congrFun h0 (some z))
      · exact zero_off i ht x.property
    let u : Option I → ℝ := fun i => i.elim 0 (fun j => x.val j)
    let M := bordered A I J
    have hM : M.transpose.mulVec u = 0 := by
      funext j
      cases j with
      | none =>
        simp only [M,u,Matrix.mulVec,dotProduct,Fintype.sum_option,Matrix.transpose_apply,bordered,
          Option.elim_none,Option.elim_some,zero_mul,add_zero,mul_zero,zero_add,neg_one_mul,
          Finset.sum_neg_distrib,Pi.zero_apply]
        rw [supported_sum I x.val ho,←mass_apply,hm,neg_zero]
      | some j =>
        have hv := tight j j.property x.property
        change charge j x.val - v*mass x.val = 0 at hv
        simp only [hm,mul_zero,sub_zero,ca,colPay] at hv
        simp only [M,u,Matrix.mulVec,dotProduct,Fintype.sum_option,Matrix.transpose_apply,bordered,
          Option.elim_none,Option.elim_some,mul_zero,zero_add,Pi.zero_apply]
        have hh := supported_sum I (fun i => x.val i*A i j) (fun i hi => by simp [ho i hi])
        simpa only [mul_comm (A _ _)] using hh.trans hv
    have ht := transpose_injective M (by simpa [J,Fintype.card_option] using he) hinj
    have hu : u = 0 := ht (hM.trans (Matrix.mulVec_zero _).symm)
    change x = 0
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · exact congrFun hu (some ⟨i,hi⟩)
    · exact ho i hi
  have H := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_pi,Fintype.card_option,Fintype.card_coe] at H
  have d : D.card = T.card-J.card := (Finset.card_sdiff hI).trans (by rw [he])
  exact H.trans_eq (by rw [d])

/-- Add fresh columns while retaining all the rows. -/
def extend {L : ℕ} (B : R → C → ℝ) (A : Fin L → R → ℝ) : R → (C ⊕ Fin L) → ℝ :=
  fun i => Sum.elim (B i) (fun j => A j i)

/-- If a full optimal column mix is supported on the kept columns, the
opposing strategy is in the optimal face of the kept game, at the same
value, and must pass every added column. -/
theorem capture {L : ℕ} {B : R → C → ℝ} {A : Fin L → R → ℝ} {w : ℝ}
    {p : R → ℝ} {q : C ⊕ Fin L → ℝ}
    (hp : RowOptimalAt (extend B A) w p) (hq : ColOptimalAt (extend B A) w q)
    (supp : ∀ j, q (.inr j) = 0) :
    RowOptimalAt B w p ∧ ColOptimalAt B w (fun j => q (.inl j)) ∧
      ∀ j, w ≤ ∑ i, A j i*p i := by
  refine ⟨⟨hp.1,fun j => hp.2 (.inl j)⟩,⟨⟨fun j => hq.1.1 (.inl j),?_⟩,?_⟩,?_⟩
  · simpa [Fintype.sum_sum_type,supp] using hq.1.2
  · intro i
    simpa [extend,rowPay,Fintype.sum_sum_type,supp] using hq.2 i
  · intro j
    simpa [extend,colPay,mul_comm] using hp.2 (.inr j)

/-- For a fixed retained game, a fresh individually symmetric column law
cannot usually preserve its positive value when its row-optimal face is
small. There is no union over its optimizers or over their supports. -/
theorem extension_probability [Nonempty R] [Nonempty C] {B : R → C → ℝ} {w : ℝ}
    {p : R → ℝ} {q : C → ℝ} (hp : RowOptimalAt B w p) (hq : IsVertex (ColOptimalAt B w) q)
    (hw : 0 < w) (L : ℕ) (ν : Fin L → Measure (R → ℝ)) [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j)) :
    (2:ℝ≥0∞)^L * (Measure.pi ν) {A | ∃ v x y, RowOptimalAt (extend B A) v x ∧
      ColOptimalAt (extend B A) v y ∧ ∀ j, y (.inr j) = 0} ≤
      capacity L ((tightRows B w q).card-(support q).card+1) := by
  have subs : {A | ∃ v x y, RowOptimalAt (extend B A) v x ∧ ColOptimalAt (extend B A) v y ∧
      ∀ j, y (.inr j) = 0} ⊆ strictPass (rowSpan B w) L := by
    rintro A ⟨v,x,y,hx,hy,he⟩
    obtain ⟨hx',hy',hpass⟩ := capture hx hy he
    have eqw := saddle_value_unique hp hq.1 hx' hy'
    subst v
    exact ⟨x,Submodule.subset_span hx',fun j => hw.trans_le (hpass j)⟩
  apply (mul_le_mul_left' (measure_mono subs) _).trans
  apply (independent_columns (rowSpan B w) L ν sym).trans
  exact_mod_cast capacity_mono L (face_dimension hp hq)

/-- Retain the cost of every prescribed sign-invariant selection rule.
Summing over an actual partition into masks is then legitimate. -/
theorem filtered_extension_probability {B : R → C → ℝ} {w : ℝ}
    {p : R → ℝ} {q : C → ℝ} (hp : RowOptimalAt B w p) (hq : IsVertex (ColOptimalAt B w) q)
    (hw : 0 < w) (L : ℕ) (ν : Fin L → Measure (R → ℝ)) [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j))
    (W : Set (Fin L → R → ℝ)) (hm : MeasurableSet W) (keep : ∀ s, flip s ⁻¹' W = W) :
    (2:ℝ≥0∞)^L * (Measure.pi ν) ({A | ∃ v x y, RowOptimalAt (extend B A) v x ∧
      ColOptimalAt (extend B A) v y ∧ ∀ j, y (.inr j) = 0} ∩ W) ≤
      capacity L ((tightRows B w q).card-(support q).card+1) * (Measure.pi ν) W := by
  have sub : {A | ∃ v x y, RowOptimalAt (extend B A) v x ∧ ColOptimalAt (extend B A) v y ∧
      ∀ j, y (.inr j) = 0} ⊆ strictPass (rowSpan B w) L := by
    rintro A ⟨v,x,y,hx,hy,he⟩
    obtain ⟨hx',hy',hpass⟩ := capture hx hy he
    obtain rfl := saddle_value_unique hp hq.1 hx' hy'
    exact ⟨x,Submodule.subset_span hx',fun j => hw.trans_le (hpass j)⟩
  apply (mul_le_mul_left' (measure_mono (inter_subset_inter_left W sub)) _).trans
  apply (filtered_columns (rowSpan B w) L ν sym W hm keep).trans
  apply mul_le_mul_right'
  exact_mod_cast capacity_mono L (face_dimension hp hq)

/-- The actual outside-mask event of an exposed circuit is invariant under
independent flips of every remaining column. -/
def misses {L : ℕ} (coeff : R → ℝ) : Set (Fin L → R → ℝ) :=
  {A | ∀ j, ∑ i, coeff i*A j i ≠ 0}

theorem misses_measurable {L : ℕ} (coeff : R → ℝ) : MeasurableSet (misses (L := L) coeff) := by
  change MeasurableSet {A : Fin L → R → ℝ | ∀ j, ∑ i, coeff i*A j i ≠ 0}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun j => (measurableSet_eq_fun (by fun_prop) measurable_const).compl

theorem misses_flip {L : ℕ} (coeff : R → ℝ) (s : Fin L → Bool) : flip s ⁻¹' misses coeff = misses coeff := by
  ext A
  change (∀ j, ∑ i, coeff i*(signScalar (s j)*A j i) ≠ 0) ↔ _
  apply forall_congr'
  intro j
  cases h : s j <;> simp [signScalar,Finset.sum_neg_distrib]

/-- At value zero, strict sign counting cannot control weak inequalities:
even a probability-one deterministic family of zero columns passes every
nonnegative-payoff test. -/
theorem zero_columns_pass (L : ℕ) (p : R → ℝ) :
    ∀ j : Fin L, 0 ≤ ∑ i, (0 : Fin L → R → ℝ) j i*p i := by simp

theorem iid_column_symmetric (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    MeasurePreserving (fun x : R → ℝ => -x) (Measure.pi fun _ : R => μ)
      (Measure.pi fun _ : R => μ) :=
  measurePreserving_pi (f := fun _ (x : ℝ) => -x) _ _ fun _ => sym

omit [Fintype R] in
private theorem pad_optimal {L : ℕ} {B : R → C → ℝ} {A : Fin L → R → ℝ} {v : ℝ}
    {x : C → ℝ} (hx : ColOptimalAt B v x) :
    ColOptimalAt (extend B A) v (SupportLaw.pad x) :=
  ⟨SupportLaw.isStrategy_pad hx.1,fun i => by
    simpa [extend,SupportLaw.pad,rowPay,Fintype.sum_sum_type] using hx.2 i⟩

/-- Projection onto the kept coordinates preserves the vertex, and both
counts in its surplus are unchanged. -/
theorem capture_vertex {L : ℕ} {B : R → C → ℝ} {A : Fin L → R → ℝ} {v : ℝ}
    {p : R → ℝ} {q : C ⊕ Fin L → ℝ} (hp : RowOptimalAt (extend B A) v p)
    (hq : IsVertex (ColOptimalAt (extend B A) v) q) (supp : ∀ j, q (.inr j) = 0) :
    let x := fun j => q (.inl j)
    IsVertex (ColOptimalAt B v) x ∧ (tightRows B v x = tightRows (extend B A) v q) ∧
      (support x).card = (support q).card := by
  classical
  intro x
  have e : q = SupportLaw.pad x := by
    funext j; cases j with
    | inl j => rfl
    | inr j => exact supp j
  obtain ⟨_,hx,_⟩ := capture hp hq.1 supp
  refine ⟨⟨hx,?_⟩,?_,?_⟩
  · intro y t hy ht hxt
    have he : (fun j => q j+t*(q j-SupportLaw.pad y j)) =
        SupportLaw.pad (S := Fin L) (fun j => x j+t*(x j-y j)) := by
      funext j; cases j with
      | inl j => rfl
      | inr j => simp [supp,SupportLaw.pad]
    have res := hq.2 (SupportLaw.pad y) t (pad_optimal hy) ht (he ▸ pad_optimal hxt)
    exact funext fun j => congrFun res (.inl j)
  · ext i
    simp [tightRows,rowPay,Fintype.sum_sum_type,x,supp,extend]
  · have hset : support q = (support x).map (Function.Embedding.inl : C ↪ C ⊕ Fin L) := by
      ext j; cases j <;> simp [support,x,supp,Finset.mem_map,Function.Embedding.inl_apply]
    rw [hset,Finset.card_map]

/-- The existential event in the original expanded board. The value,
vertex, its support, and the number of tight rows may all depend on the
fresh observations. -/
def smallExtension {L : ℕ} (B : R → C → ℝ) (d : ℕ) : Set (Fin L → R → ℝ) :=
  {A | ∃ v p q, 0 < v ∧ RowOptimalAt (extend B A) v p ∧ IsVertex (ColOptimalAt (extend B A) v) q ∧
    (∀ j, q (.inr j) = 0) ∧ (tightRows (extend B A) v q).card-(support q).card ≤ d}

/-- Uniform in the retained board, with no hypothesis on its rank or
optimal face. One hypothetical original-board extension supplies the
small-dimensional face for *every* realization of the fresh columns. -/
theorem small_extension_bound (B : R → C → ℝ) (L d : ℕ) (ν : Fin L → Measure (R → ℝ))
    [∀ j, IsProbabilityMeasure (ν j)] (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j))
    (W : Set (Fin L → R → ℝ)) (hm : MeasurableSet W) (keep : ∀ s, flip s ⁻¹' W = W) :
    (2:ℝ≥0∞)^L * (Measure.pi ν) (smallExtension B d ∩ W) ≤
      capacity L (d+1) * (Measure.pi ν) W := by
  classical
  by_cases h : (smallExtension (L := L) B d).Nonempty
  · obtain ⟨A,v,p,q,hv,hp,hq,hs,hgap⟩ := h
    obtain ⟨hp',_,_⟩ := capture hp hq.1 hs
    obtain ⟨hq',et,es⟩ := capture_vertex hp hq hs
    have bd := filtered_extension_probability hp' hq' hv L ν sym W hm keep
    rw [et,es] at bd
    apply (le_trans (mul_le_mul_left' (measure_mono (inter_subset_inter_left W ?_)) _)
      (bd.trans (mul_le_mul_right' (Nat.cast_le.mpr (capacity_mono L (Nat.succ_le_succ hgap))) _)))
    rintro A' ⟨w,x,y,_,hx,hy,hy0,_⟩
    exact ⟨w,x,y,hx,hy.1,hy0⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

/-- Integrating over the exposed data retains the actual joint mass of the
mask. No factor for the number of masks is introduced by this estimate. -/
theorem exposed_mask_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Ω → R → C → ℝ) (L d : ℕ) (ν : Fin L → Measure (R → ℝ))
    [∀ j, IsProbabilityMeasure (ν j)] (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j))
    (Z W : Set (Ω × (Fin L → R → ℝ))) (hZ : MeasurableSet Z) (hW : MeasurableSet W)
    (keep : ∀ t s, flip s ⁻¹' (Prod.mk t ⁻¹' W) = Prod.mk t ⁻¹' W)
    (captureZ : ∀ t A, (t,A) ∈ Z → A ∈ smallExtension (B t) d ∧ (t,A) ∈ W) :
    (2:ℝ≥0∞)^L*(P.prod (Measure.pi ν)) Z ≤ capacity L (d+1)*(P.prod (Measure.pi ν)) W := by
  rw [Measure.prod_apply hZ,Measure.prod_apply hW]
  have hs (t : Ω) : (2:ℝ≥0∞)^L*(Measure.pi ν) (Prod.mk t ⁻¹' Z) ≤
      capacity L (d+1)*(Measure.pi ν) (Prod.mk t ⁻¹' W) :=
    (mul_le_mul_left' (measure_mono (show Prod.mk t ⁻¹' Z ⊆ smallExtension (B t) d ∩
      (Prod.mk t ⁻¹' W) from fun A h => captureZ t A h)) _).trans
      (small_extension_bound _ L d ν sym _ (measurable_prodMk_left hW) (keep t))
  rw [←lintegral_const_mul _ (measurable_measure_prodMk_left hZ),
    ←lintegral_const_mul _ (measurable_measure_prodMk_left hW)]
  exact lintegral_mono hs

end GameUniqueness.OptimalFaceSigns
