import MatrixGames.FiniteMatrixMinimax
import MatrixGames.FiniteGameValueTails

/-! The measurable saddle value on iid columns and its endpoint moment. -/

namespace GameUniqueness
open MeasureTheory Set
open scoped BigOperators

/-- The exact saddle value of the board stored by columns. -/
noncomputable def boardValue {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n → ℝ) : ℝ := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Classical.choose (exists_saddle (R := Fin n) (C := Fin n) (fun i j => b j i))

theorem boardValue_spec {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n → ℝ) :
    ∃ p q, RowOptimalAt (fun i j => b j i) (boardValue hn b) p ∧
      ColOptimalAt (fun i j => b j i) (boardValue hn b) q := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Classical.choose_spec (exists_saddle (R := Fin n) (C := Fin n) (fun i j => b j i))

theorem boardValue_threshold {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (boardValue hn) ⁻¹' Ioi t = aboveEvent n t := by
  ext b
  obtain ⟨p, q, hp, hq⟩ := boardValue_spec hn b
  exact (guaranteesAbove_iff hp hq).symm

theorem measurable_boardValue {n : ℕ} (hn : 0 < n) : Measurable (boardValue hn) := by
  classical
  apply measurable_of_Ioi
  intro t
  rw [boardValue_threshold]
  apply IsOpen.measurableSet
  let U := fun p : Fin n → ℝ =>
    ⋂ j : Fin n, {b : Fin n → Fin n → ℝ | t < colPay (fun i j => b j i) p j}
  have hU (p : Fin n → ℝ) : IsOpen (U p) := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt continuous_const
    dsimp [colPay]
    fun_prop
  have he : aboveEvent n t = ⋃ (p : Fin n → ℝ) (_ : IsStrategy p), U p := by
    ext b
    simp [aboveEvent, guaranteesAbove, U]
  rw [he]
  exact isOpen_iUnion (fun p => isOpen_iUnion (fun _ => hU p))

theorem iid_boardValue_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 0 < n) (t : ℝ) :
    μ (Ioi t) ^ n ≤ iidColumns μ n ((boardValue hn) ⁻¹' Ioi t) ∧
    iidColumns μ n ((boardValue hn) ⁻¹' Ioi t) ≤ (1 - μ (Iic t) ^ n) ^ n := by
  rw [boardValue_threshold]
  exact iid_value_tail_bounds μ hn t

theorem iid_positive_endpoint_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 0 < n) (h₂ : Integrable (fun x : ℝ => x ^ 2) μ) :
    let f := fun b => (max (boardValue hn b) 0) ^ (2*n)
    Integrable f (iidColumns μ n) ∧
      ∫ b, f b ∂(iidColumns μ n) ≤ (n * (∫ x, x ^ 2 ∂μ)) ^ n := by
  classical
  let f := fun b => (max (boardValue hn b) 0) ^ (2*n)
  let H := fun b : Fin n → Fin n → ℝ => ∏ j, ∑ i, b j i ^ 2
  have hnonneg (b) : 0 ≤ f b :=
    pow_nonneg (le_max_right _ _) _
  have hbound (b) : f b ≤ H b := by
    obtain ⟨p, q, hp, _⟩ := boardValue_spec hn b
    by_cases h : 0 ≤ boardValue hn b
    · simpa [f, H, max_eq_left h] using endpoint_column_majorant hp h
    · have hz : 2*n ≠ 0 := by omega
      simp only [f, max_eq_right (le_of_not_ge h), zero_pow hz]
      exact Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg (b j i)))
  obtain ⟨hH, hI⟩ := endpoint_majorant_integral μ n h₂
  have hfm : Measurable f := ((measurable_boardValue hn).max measurable_const).pow_const _
  have hf : Integrable f (iidColumns μ n) := hH.mono' hfm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun b => by simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg b)] using hbound b)
  exact ⟨hf, (integral_mono hf hH hbound).trans hI.le⟩

private def flattenColumns (n : ℕ) :
    (Fin n → Fin n → ℝ) ≃ᵐ ((Fin n × Fin n) → ℝ) where
  toFun b := fun u => b u.1 u.2
  invFun b := fun i j => b (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) => b u.1 u.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun (b : (Fin n × Fin n) → ℝ) (i j : Fin n) => b (i,j))
    fun_prop

theorem iidColumns_flatten (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (flattenColumns n) (iidColumns μ n)
      (Measure.pi fun _ : Fin n × Fin n => μ) := by
  refine ⟨(flattenColumns n).measurable, (Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply (flattenColumns n).measurable (MeasurableSet.univ_pi hs)]
  have he : (flattenColumns n) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin n => Set.univ.pi (fun j : Fin n => s (i,j))) := by
    ext b
    constructor
    · intro hb i _ j _
      exact hb (i,j) (Set.mem_univ _)
    · intro hb ⟨i,j⟩ _
      exact hb i (Set.mem_univ i) j (Set.mem_univ j)
  rw [he]
  simp only [iidColumns, Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun u : Fin n × Fin n => μ (s u))).symm

theorem iidColumns_transpose (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun b : Fin n → Fin n → ℝ => fun i j => b j i)
      (iidColumns μ n) (iidColumns μ n) := by
  let f := iidColumns_flatten μ n
  let s := measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => μ)
    (Equiv.prodComm (Fin n) (Fin n))
  exact (MeasurePreserving.symm (flattenColumns n) f).comp (s.comp f)

/-- Every finite real iid entry law with a second moment gives an actual absolute
game-value moment of order 2n. -/
theorem iid_absolute_endpoint_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 0 < n) (h₂ : Integrable (fun x : ℝ => x ^ 2) μ) :
    let f := fun b => |boardValue hn b| ^ (2*n)
    Integrable f (iidColumns μ n) ∧
      ∫ b, f b ∂(iidColumns μ n) ≤ 2 * (n * (∫ x, x ^ 2 ∂μ)) ^ n := by
  classical
  let f := fun b => |boardValue hn b| ^ (2*n)
  let H := fun b : Fin n → Fin n → ℝ => ∏ j, ∑ i, b j i ^ 2
  let T := fun b : Fin n → Fin n → ℝ => fun i j => b j i
  let ν := iidColumns μ n
  have hT : MeasurePreserving T ν ν := iidColumns_transpose μ n
  obtain ⟨hH, hI⟩ := endpoint_majorant_integral μ n h₂
  have hH' : Integrable H ν := hH
  have hHT : Integrable (H ∘ T) ν := (hT.integrable_comp hH'.1).mpr hH'
  have hIT : (∫ b, (H ∘ T) b ∂ν) = ∫ b, H b ∂ν := by
    conv_rhs => rw [← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hH'.1)).symm
  have hpos (b) : 0 ≤ H b :=
    Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg (b j i)))
  have hbound (b) : f b ≤ H b + (H ∘ T) b := by
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
    by_cases h : 0 ≤ boardValue hn b
    · have hb : f b ≤ H b := by
        simpa [f, H, abs_of_nonneg h] using endpoint_column_majorant hp h
      exact hb.trans (le_add_of_nonneg_right (hpos (T b)))
    · have hp' : RowOptimalAt (fun i j => -b i j) (-boardValue hn b) q := by
        refine ⟨hq.1, fun i => ?_⟩
        simpa [colPay, rowPay, mul_neg, Finset.sum_neg_distrib, mul_comm] using
          neg_le_neg (hq.2 i)
      have hb : f b ≤ (H ∘ T) b := by
        simpa [f, H, T, Function.comp_def, abs_of_neg (lt_of_not_ge h)] using
          endpoint_column_majorant hp' (neg_nonneg.mpr (le_of_not_ge h))
      exact hb.trans (le_add_of_nonneg_left (hpos b))
  have hfm : Measurable f := (continuous_abs.measurable.comp (measurable_boardValue hn)).pow_const _
  have hnf (b) : 0 ≤ f b := pow_nonneg (abs_nonneg _) _
  have hf : Integrable f ν := (hH'.add hHT).mono' hfm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun b => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hnf b), Pi.add_apply] using hbound b)
  refine ⟨hf, (integral_mono hf (hH'.add hHT) hbound).trans ?_⟩
  change (∫ b, H b + (H ∘ T) b ∂ν) ≤ _
  rw [integral_add hH' hHT, hIT]
  change (∫ b, H b ∂ν) + (∫ b, H b ∂ν) ≤ _
  change (∫ b, H b ∂ν) = _ at hI
  rw [hI, two_mul]

end GameUniqueness
