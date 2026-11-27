import MatrixGames.RectangularCoverFormula
import MatrixGames.TightConstraintsUnderSmoothing

/-! A low-dimensional optimal face can pass only polynomially many strict
sign patterns on fresh columns.  Column laws may differ, with arbitrary
dependence inside each column, and may have atoms. -/
namespace GameUniqueness.OptimalFaceSigns
open Set MeasureTheory Arrangements
open scoped BigOperators ENNReal Classical

def capacity (n d : ℕ) : ℕ := ∑ k ∈ Finset.range (d+1), n.choose k

private theorem cap_step (n d : ℕ) :
    capacity (n+1) (d+1) = capacity n (d+1) + capacity n d := by
  unfold capacity
  have a := Finset.sum_range_succ' (fun k => (n+1).choose k) (d+1)
  have b := Finset.sum_range_succ' (fun k => n.choose k) (d+1)
  simp only [Nat.choose_succ_succ,Finset.sum_add_distrib,Nat.choose_zero_right,Nat.succ_eq_add_one] at a b
  omega

theorem capacity_mono (n : ℕ) {d k : ℕ} (h : d ≤ k) : capacity n d ≤ capacity n k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h)) (by intros; omega)

private theorem strict_count_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) (fs : List (Form E)) :
    strictCount K fs ≤ (capacity fs.length (Module.finrank ℝ K) : ℕ) := by
  induction fs generalizing K with
  | nil =>
    have one := capacity_mono 0 (Nat.zero_le (Module.finrank ℝ K))
    simp only [capacity,Finset.sum_range_one,Nat.choose_zero_right] at one
    change (if ∃ x ∈ K, x ∈ (univ : Set E) then (1:ℤ) else 0)+0 ≤ _
    simp only [if_pos (show ∃ x ∈ K, x ∈ (univ : Set E) from ⟨0,K.zero_mem,mem_univ _⟩),add_zero]
    exact_mod_cast one
  | cons f fs ih =>
    rw [deletion_restriction]
    by_cases h : K ≤ LinearMap.ker f.toLinearMap
    · simp only [if_pos h,inf_eq_left.mpr h,neg_one_mul,add_neg_cancel]
      positivity
    · let K' := K ⊓ LinearMap.ker f.toLinearMap
      have H : Module.finrank ℝ K' + 1 = Module.finrank ℝ K := by
        let g := f.toLinearMap.comp K.subtype
        have hg : g ≠ 0 := fun hg => h (fun x hx =>
          show f x = 0 from DFunLike.congr_fun hg (⟨x,hx⟩ : K))
        have e := (Submodule.comapSubtypeEquivOfLe
          (show K ⊓ LinearMap.ker f.toLinearMap ≤ K from inf_le_left)).finrank_eq
        rw [Submodule.comap_inf,Submodule.comap_subtype_self,top_inf_eq] at e
        have z := Module.Dual.finrank_ker_add_one_of_ne_zero hg
        rw [LinearMap.ker_comp] at z
        change Module.finrank ℝ (K ⊓ LinearMap.ker f.toLinearMap : Submodule ℝ E)+1 = _
        omega
      simp only [if_neg h,one_mul,List.length_cons,←H,cap_step,Nat.cast_add]
      exact add_le_add (H ▸ ih K) (ih K')

/-- Number of strictly realizable signs of n linear forms restricted to K.
This upper bound also covers zero forms and repeated hyperplanes. -/
theorem sign_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) {n : ℕ} (fs : Fin n → Form E) :
    (∑ s : Fin n → Bool, if ∃ x ∈ K, x ∈ RankGame.region fs s then 1 else 0 : ℕ)
      ≤ capacity n (Module.finrank ℝ K) := by
  let hitK := fun C : Set E => if ∃ x ∈ K, x ∈ C then (1:ℤ) else 0
  have e := RankGame.sum_cells fs [] hitK
  simp only [List.append_nil,cells,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,univ_inter] at e
  have h := strict_count_le K (List.ofFn fs)
  change ((cells (List.ofFn fs)).map hitK).sum ≤ _ at h
  rw [e,List.length_ofFn] at h
  exact_mod_cast (by simpa only [hitK,apply_ite,Int.natCast_one,Int.natCast_zero] using h :
    (∑ s : Fin n → Bool, (if ∃ x ∈ K, x ∈ RankGame.region fs s then (1:ℤ) else 0)) ≤
      (capacity n (Module.finrank ℝ K):ℤ))

variable {R : Type*} [Fintype R]

private noncomputable def forms {n : ℕ} (A : Fin n → R → ℝ) (j : Fin n) : Form (R → ℝ) :=
  ∑ i : R, A j i • ContinuousLinearMap.proj i

private theorem forms_apply {n : ℕ} (A : Fin n → R → ℝ) (j : Fin n) (p : R → ℝ) :
    forms A j p = ∑ i, A j i*p i := by
  simp [forms,ContinuousLinearMap.sum_apply,smul_eq_mul]

def strictPass (K : Submodule ℝ (R → ℝ)) (n : ℕ) : Set (Fin n → R → ℝ) :=
  {A | ∃ p ∈ K, ∀ j, 0 < ∑ i, A j i*p i}

theorem isOpen_strictPass (K : Submodule ℝ (R → ℝ)) (n : ℕ) : IsOpen (strictPass K n) := by
  have e : strictPass K n = ⋃ p : K, ⋂ j : Fin n, {A | 0 < ∑ i, A j i*p.val i} := by
    ext A
    simp [strictPass]
  rw [e]
  apply isOpen_iUnion
  intro p
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt continuous_const (show Continuous (fun A : Fin n → R → ℝ => ∑ i, A j i*p.val i)
    by fun_prop)

def flip {n : ℕ} (s : Fin n → Bool) (A : Fin n → R → ℝ) : Fin n → R → ℝ :=
  fun j i => signScalar (s j)*A j i

omit [Fintype R] in
private theorem product_flip (n : ℕ) (ν : Fin n → Measure (R → ℝ))
    [∀ j, IsProbabilityMeasure (ν j)] (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j))
    (s : Fin n → Bool) : MeasurePreserving (flip s) (Measure.pi ν) (Measure.pi ν) := by
  apply measurePreserving_pi (f := fun j (x : R → ℝ) i => signScalar (s j)*x i) ν ν
  intro j
  cases h : s j <;> first
  | simpa [h,signScalar] using sym j
  | simpa [h,signScalar] using MeasurePreserving.id (ν j)

/-- Sign averaging works for a finite unnormalized joint measure as well. -/
theorem invariant_columns (K : Submodule ℝ (R → ℝ)) (n : ℕ) (P : Measure (Fin n → R → ℝ))
    (mp : ∀ s, MeasurePreserving (flip s) P P) :
    (2 : ℝ≥0∞)^n*P (strictPass K n) ≤ capacity n (Module.finrank ℝ K) * P univ := by
  classical
  let U := strictPass K n
  have hm : MeasurableSet U := (isOpen_strictPass K n).measurableSet
  let F := fun (s : Fin n → Bool) => (flip s ⁻¹' U).indicator (fun _ => (1:ℝ≥0∞))
  have fm s : Measurable (F s) := measurable_const.indicator ((mp s).measurable hm)
  have hme s : (∫⁻ A, F s A ∂P) = P U :=
    (lintegral_indicator_one ((mp s).measurable hm)).trans ((mp s).measure_preimage hm.nullMeasurableSet)
  have pt (A : Fin n → R → ℝ) : (∑ s, F s A) ≤ capacity n (Module.finrank ℝ K) := by
    have e (s : Fin n → Bool) : flip s A ∈ U ↔ ∃ p ∈ K, p ∈ RankGame.region (forms A) s := by
      apply exists_congr
      intro p
      apply and_congr_right
      intro _
      apply forall_congr'
      intro j
      change (0 < ∑ i, (signScalar (s j)*A j i)*p i) ↔ 0 < signScalar (s j)*forms A j p
      simp only [forms_apply,Finset.mul_sum,mul_assoc]
    have e' (s : Fin n → Bool) : F s A =
        ((if ∃ p ∈ K, p ∈ RankGame.region (forms A) s then 1 else 0 : ℕ):ℝ≥0∞) := by
      simp [F,indicator_apply,e,apply_ite]
    simp_rw [e']
    exact_mod_cast sign_count K (forms A)
  have mb := lintegral_mono (μ := P) pt
  rw [lintegral_finset_sum _ (fun s _ => fm s)] at mb
  simpa only [hme,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,lintegral_const] using mb

/-- Actual independent centrally symmetric fresh columns obey the strict
sign bound, even when the column coordinates are dependent and atomic. -/
theorem independent_columns (K : Submodule ℝ (R → ℝ)) (n : ℕ) (ν : Fin n → Measure (R → ℝ))
    [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j)) :
    (2 : ℝ≥0∞)^n*(Measure.pi ν) (strictPass K n) ≤ capacity n (Module.finrank ℝ K) := by
  simpa using invariant_columns K n _ (product_flip n ν sym)

/-- Conditioning on an arbitrary sign-invariant column selection criterion
costs its own probability.  Thus enumerating a random mask does not incur
a union bound over all masks. -/
theorem filtered_columns (K : Submodule ℝ (R → ℝ)) (n : ℕ) (ν : Fin n → Measure (R → ℝ))
    [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j))
    (W : Set (Fin n → R → ℝ)) (hm : MeasurableSet W) (keep : ∀ s, flip s ⁻¹' W = W) :
    (2 : ℝ≥0∞)^n*(Measure.pi ν) (strictPass K n ∩ W) ≤
      capacity n (Module.finrank ℝ K) * (Measure.pi ν) W := by
  let P := Measure.pi ν
  have pres (s) : MeasurePreserving (flip s) (P.restrict W) (P.restrict W) := by
    let mp := product_flip n ν sym s
    refine ⟨mp.measurable,Measure.ext fun V hV => ?_⟩
    rw [Measure.map_apply mp.measurable hV,Measure.restrict_apply (mp.measurable hV),
      Measure.restrict_apply hV,←keep s,←preimage_inter,mp.measure_preimage (hV.inter hm).nullMeasurableSet,
      keep s]
  simpa only [Measure.restrict_apply (isOpen_strictPass K n).measurableSet,
    Measure.restrict_apply_univ] using invariant_columns K n (P.restrict W) pres

end GameUniqueness.OptimalFaceSigns
