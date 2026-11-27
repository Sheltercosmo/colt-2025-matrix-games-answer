import MatrixGames.MixedMatrixSingularityBounds

/-! All nonzero entries of an affine dependence among equal-payoff rows
force atomic payoffs throughout the exposed strategy support. -/

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

variable {n : ℕ}
private abbrev U (n : ℕ) := Fin (n+1)

private def trunc (T : Finset (U n)) (r : U n → ℝ) : U n → ℝ :=
  fun i => if i ∈ T then r i else 0

private def generators (T J : Finset (U n)) (j : U n) (D : Fin n → U n → ℝ) :
    Option (Fin n) → U n → ℝ
  | none => trunc T (fun _ => 1)
  | some k => if j.succAbove k ∈ J then trunc T (D k) else 0

private theorem col_mem_span (T J : Finset (U n)) {j : U n} (A : U n → U n → ℝ)
    (q : U n → ℝ) {v : ℝ} (hj : q j ≠ 0) (hs : ∀ k ∉ J, q k = 0)
    (hp : ∀ i ∈ T, ∑ k, A k i*q k = v) :
    trunc T (A j) ∈ Submodule.span ℝ (range (generators T J j (omitRow j A))) := by
  let g := generators T J j (omitRow j A)
  let W := Submodule.span ℝ (range g)
  have hg (u : Option (Fin n)) : g u ∈ W := Submodule.subset_span (mem_range_self u)
  have he : q j • trunc T (A j) =
      v • g none - ∑ k, q (j.succAbove k) • g (some k) := by
    funext i
    simp only [Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    by_cases hi : i ∈ T
    · have ho (k : Fin n) : q (j.succAbove k)*g (some k) i =
          A (j.succAbove k) i * q (j.succAbove k) := by
        by_cases hk : j.succAbove k ∈ J
        · simp [g,generators,trunc,omitRow,hk,hi,mul_comm]
        · simp [g,generators,hs _ hk]
      have h := hp i hi
      rw [Fin.sum_univ_succAbove (fun k => A k i*q k) j] at h
      simp only [ho]
      simp [g,generators,trunc,hi]
      linarith [mul_comm (q j) (A j i)]
    · have hzero (k : Fin n) : g (some k) i = 0 := by
        by_cases hk : j.succAbove k ∈ J <;> simp [g,generators,trunc,hk,hi]
      simp [hzero,g,generators,trunc,hi]
  have hh : q j • trunc T (A j) ∈ W := by
    rw [he]
    exact W.sub_mem (W.smul_mem _ (hg none)) (W.sum_mem fun k _ => W.smul_mem _ (hg (some k)))
  exact (Submodule.smul_mem_iff W hj).mp hh

private theorem fixed_column (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (T J : Finset (U n)) (i j : U n) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ (q w : U n → ℝ) (v : ℝ), q j ≠ 0 → w i ≠ 0 →
      (∀ k ∉ J, q k = 0) → (∀ u ∉ T, w u = 0) →
      (∀ u ∈ T, ∑ k, A k u*q k = v) → (∑ u, w u = 0) →
      (∀ k ∈ J, rowDot (A k) w = 0) → A j i ∈ atomSet μ := by
  let R := U n → ℝ
  let D := Fin n → R
  let ν := Measure.pi fun _ : U n => μ
  let ρ := Measure.pi fun _ : Fin n => ν
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let E : Set (D × R) := {z | trunc T z.2 ∈ Submodule.span ℝ (range (generators T J j z.1)) ∧
    z.2 i ∉ atomSet μ}
  have hm : MeasurableSet E := by
    apply MeasurableSet.inter _
      ((atomSet_countable μ).measurableSet.compl.preimage ((measurable_pi_apply i).comp measurable_snd))
    change MeasurableSet ((fun z : D × R => (generators T J j z.1,trunc T z.2)) ⁻¹'
      {p | p.2 ∈ Submodule.span ℝ (Set.range p.1)})
    apply span_event_meas.preimage
    apply Measurable.prodMk
    · apply measurable_pi_lambda
      intro k
      cases k with
      | none => exact measurable_const
      | some k =>
        by_cases hk : j.succAbove k ∈ J
        · simp only [generators,if_pos hk]
          apply measurable_pi_lambda
          intro u
          by_cases hu : u ∈ T
          · simpa [trunc,hu] using (measurable_pi_apply u).comp
              ((measurable_pi_apply k).comp (measurable_fst : Measurable (@Prod.fst D R)))
          · simp [trunc,hu]
        · simp [generators,hk]
    · apply measurable_pi_lambda
      intro u
      by_cases hu : u ∈ T
      · simpa [trunc,hu] using (measurable_pi_apply u).comp (measurable_snd : Measurable (@Prod.snd D R))
      · simp [trunc,hu]
  let bad : Set (D × R) := {z | ν (Prod.mk z.1 ⁻¹' E) ≤ 0} ∩ E
  have hb : MeasurableSet bad :=
    (measurableSet_le ((measurable_measure_prodMk_left hm).comp measurable_fst) measurable_const).inter hm
  have hz : (ρ.prod ν) bad = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply fresh_test_le _ _ hb
    intro B
    by_cases h : ν (Prod.mk B ⁻¹' E) ≤ 0
    · exact (measure_mono (fun _ hx => hx.2)).trans h
    · have he : Prod.mk B ⁻¹' bad = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,hr⟩ => h hr.1)
      simp [he]
  let chart := fun A : U n → R => (omitRow j A,A j)
  have hchart : MeasurePreserving chart (iidColumns μ (n+1)) (ρ.prod ν) := iid_delete_chart ν j
  have hnone : ∀ᵐ A ∂iidColumns μ (n+1), chart A ∉ bad := by
    rw [ae_iff]
    simpa only [not_not] using (hchart.measure_preimage hb.nullMeasurableSet).trans hz
  filter_upwards [hnone] with A ha
  intro q w v hj hi hs hw hp hw₀ horth
  by_contra hx
  have hdot (r : R) : rowDot (trunc T r) w = rowDot r w := by
    apply sum_congr rfl
    intro u _
    by_cases hu : u ∈ T <;> simp [trunc,hu,hw]
  have hgener (k : Option (Fin n)) : rowDot (generators T J j (omitRow j A) k) w = 0 := by
    cases k with
    | none =>
      change rowDot (trunc T (fun _ => 1)) w = 0
      rw [hdot]
      simpa [rowDot] using hw₀
    | some k =>
      by_cases hk : j.succAbove k ∈ J
      · simpa only [generators,if_pos hk,hdot,omitRow] using horth _ hk
      · simp [generators,hk,rowDot]
  apply ha
  constructor
  · apply (measure_mono (t := {r | rowDot r w = 0 ∧ r i ∉ atomSet μ}) _).trans_eq
      (diffuse_hit_null μ w 0 i hi)
    intro r hr
    exact ⟨(hdot r).symm.trans (span_zero hgener hr.1),hr.2⟩
  · exact ⟨col_mem_span T J A q hj hs hp,hx⟩

/-- Any affine dependence on a set of equal-payoff rows is carried entirely
by atom cells in the product of the two coefficient supports. The full-measure
event is simultaneous over all row sets, column sets and real coefficients. -/
theorem ae_affine_relation_atomic (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ (T J : Finset (Fin (n+1))) (i j : Fin (n+1))
      (q w : Fin (n+1) → ℝ) (v : ℝ),
      q j ≠ 0 → w i ≠ 0 → (∀ k ∉ J, q k = 0) → (∀ u ∉ T, w u = 0) →
      (∀ u ∈ T, rowPay A q u = v) → (∑ u, w u = 0) →
      (∀ k ∈ J, colPay A w k = 0) → A i j ∈ atomSet μ := by
  have H := ae_all_iff.mpr fun T => ae_all_iff.mpr fun J => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun j => fixed_column μ (n := n) T J i j
  filter_upwards [(iidColumns_transpose μ (n+1)).quasiMeasurePreserving.ae H] with A ha
  intro T J i j q w v hj hi hs hw hp hw₀ horth
  apply ha T J i j q w v hj hi hs hw hp hw₀
  intro k hk
  exact (show rowDot (fun u => A u k) w = colPay A w k by simp [rowDot,colPay,mul_comm]).trans (horth k hk)

/-- More tight rows than active columns force a nonzero affine relation
among those rows. One column is redundant in the relation equations
because the supported strategy has a nonzero coefficient there. -/
theorem exists_surplus_relation {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → ℝ} {q : C → ℝ} {v : ℝ} (hq : IsStrategy q)
    (hs : (support q).card < (tightRows A v q).card) :
    ∃ w : R → ℝ, w ≠ 0 ∧ (∀ i ∉ tightRows A v q, w i = 0) ∧
      ∑ i, w i = 0 ∧ ∀ j ∈ support q, colPay A w j = 0 := by
  classical
  let T := tightRows A v q
  let J := support q
  obtain ⟨j,hj⟩ : ∃ j, 0 < q j := by
    by_contra h
    have hh := sum_nonpos (s := univ) (fun j _ => le_of_not_gt (fun hj => h ⟨j,hj⟩))
    linarith [hq.2]
  have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ _,hj⟩
  let S := J.erase j
  let M : Matrix (Option S) T ℝ := fun e i => e.elim 1 (fun k => A i k)
  have hdim : Fintype.card (Option S) < Fintype.card T := by
    simp only [Fintype.card_option,Fintype.card_coe,S,Finset.card_erase_of_mem hjJ]
    have := card_pos.mpr (show J.Nonempty from ⟨j,hjJ⟩)
    change J.card < T.card at hs
    omega
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [Module.finrank_pi] using hdim)
  obtain ⟨y,hy,hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let w := fun i : R => if h : i ∈ T then y ⟨i,h⟩ else 0
  have out (i : R) (hi : i ∉ T) : w i=0 := by simp [w,hi]
  have nonzero : w ≠ 0 := by
    intro hz
    apply hyne
    funext i
    simpa [w,i.property] using congrFun hz i.val
  have pull (f : R → ℝ) : (∑ i, w i*f i) = ∑ i : T, y i*f i := by
    calc
      _ = ∑ i ∈ T, w i*f i := (sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [out i hi])).symm
      _ = ∑ i : T, w i*f i := Finset.sum_subtype T (fun _ => Iff.rfl) _
      _ = _ := sum_congr rfl (fun i _ => by simp [w,i.property])
  have mass : ∑ i, w i = 0 := by
    have eqn := pull (fun _ => 1)
    simp only [mul_one] at eqn
    rw [eqn]
    simpa [M,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] using congrFun hy none
  have other (k : C) (hk : k ∈ S) : colPay A w k = 0 := by
    unfold colPay
    rw [pull]
    simpa [M,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,mul_comm] using congrFun hy (some ⟨k,hk⟩)
  have sum0 : ∑ k, colPay A w k*q k = 0 := by
    rw [← expectedPay_comm]
    calc
      _ = ∑ i, w i*v := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ T
        · rw [(mem_filter.mp hi).2]
        · simp [out i hi]
      _ = _ := by rw [←sum_mul,mass,zero_mul]
  have rest (k : C) (_ : k ∈ Finset.univ) (hk : k ≠ j) : colPay A w k*q k = 0 := by
    by_cases h : k ∈ J
    · simp [other k (mem_erase.mpr ⟨hk,h⟩)]
    · have hz : q k = 0 := le_antisymm (le_of_not_gt (fun z => h (mem_filter.mpr ⟨mem_univ _,z⟩))) (hq.1 k)
      simp [hz]
  rw [sum_eq_single j rest (by simp)] at sum0
  refine ⟨w,nonzero,out,mass,?_⟩
  intro k hk
  by_cases h : k = j
  · subst k
    exact (mul_eq_zero.mp sum0).resolve_right hj.ne'
  · exact other k (mem_erase.mpr ⟨h,hk⟩)

/-- Every surplus vertex admits a nontrivial atomic affine dependence,
under the actual iid matrix law. -/
theorem ae_surplus_relation (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ (q : Fin (n+1) → ℝ) v, IsStrategy q →
    (support q).card < (tightRows A v q).card →
    ∃ w : Fin (n+1) → ℝ, w ≠ 0 ∧ (∀ i ∉ tightRows A v q, w i = 0) ∧
      ∑ i, w i = 0 ∧ (∀ j ∈ support q, colPay A w j = 0) ∧
      ∀ i, w i ≠ 0 → ∀ j ∈ support q, A i j ∈ atomSet μ := by
  filter_upwards [ae_affine_relation_atomic μ n] with A ha
  intro q v hq hsurp
  obtain ⟨w,hw,hT,hm,hJ⟩ := exists_surplus_relation hq hsurp
  refine ⟨w,hw,hT,hm,hJ,?_⟩
  intro i hi j hj
  apply ha (tightRows A v q) (support q) i j q w v (mem_filter.mp hj).2.ne' hi _ hT _ hm hJ
  · intro k hk
    exact le_antisymm (le_of_not_gt (fun h => hk (mem_filter.mpr ⟨mem_univ _,h⟩))) (hq.1 k)
  · exact fun u hu => (mem_filter.mp hu).2

end GameUniqueness.AtomicBridge
