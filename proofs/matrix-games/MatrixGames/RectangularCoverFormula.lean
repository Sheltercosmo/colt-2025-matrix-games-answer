import MatrixGames.RectangularConvexHullBands
import MatrixGames.AtomlessnessOfGameValue
import Mathlib.Data.Finset.Sum

namespace GameUniqueness.RectangularCover
open Set MeasureTheory Arrangements
open RectangularBand (Board iid boardValue boardValue_spec measurable_boardValue)
open RankGame (region sum_cells rowForms colForms gameRankSum gameArrangement gameRankSum_submatrices selectedMatrix)
open scoped Classical ENNReal BigOperators

def flipBoard {m n : ℕ} (r : Fin m → Bool) (c : Fin n → Bool) (b : Board m n) : Board m n :=
  fun j i => flipped (fun i j => b j i) r c i j

theorem signed_board_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if RectangularBand.boardValue hm hn (flipBoard r c b) < 0 then 1 else 0 : ℤ)) = gameRankSum b := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have eq_neg (r : Fin m → Bool) (c : Fin n → Bool) :
      RectangularBand.boardValue hm hn (flipBoard r c b) < 0 ↔
        (region colForms c ∩ region (rowForms b) r).Nonempty := by
    obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hm hn (flipBoard r c b)
    rw [flipped_negative_iff (fun i j => b j i) r c hp hq]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    change signScalar (r i) * rowPay (fun i j => b j i) x i < 0 ↔
      0 < signScalar (r i) * -rowPay (fun i j => b j i) x i
    simp
  let H := fun C : Set (Fin n → ℝ) => if ∃ x ∈ (⊤ : Submodule ℝ (Fin n → ℝ)), x ∈ C then (1 : ℤ) else 0
  have h₁ := sum_cells (rowForms b) (List.ofFn colForms) H
  have h₂ (r : Fin m → Bool) := sum_cells (colForms (n := n)) [] (fun C => H (C ∩ region (rowForms b) r))
  simp only [List.append_nil] at h₂
  simp_rw [h₂] at h₁
  change _ = ((choices (gameArrangement b)).map _).sum
  rw [← strictCount_eq_rank_sum]
  change _ = ((cells (List.ofFn (rowForms b) ++ List.ofFn colForms)).map H).sum
  rw [h₁]
  simp only [cells, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, univ_inter]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  simp [H, eq_neg, Set.Nonempty]

theorem iid_preserves_flipBoard (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (r : Fin m → Bool) (c : Fin n → Bool) :
    MeasurePreserving (flipBoard r c) (iid μ m n) (iid μ m n) := by
  let g := fun (j : Fin n) (i : Fin m) (x : ℝ) => signScalar (r i) * x * signScalar (c j)
  have hg (j i) : MeasurePreserving (g j i) μ μ := by
    cases hr : r i <;> cases hc : c j <;>
      first | simpa [g, hr, hc, signScalar] using hsymm
            | simpa [g, hr, hc, signScalar] using MeasurePreserving.id μ
  exact BandLaw.preserve_coordinates (Measure.pi fun _ : Fin m => μ)
    (fun j x i => g j i (x i)) (fun j => BandLaw.preserve_coordinates μ (g j) (hg j))

/-- The exact negative-value probability as the mean of the signed rank sum of
the coordinate and payoff forms. The integer rank sum is a nonnegative count. -/
theorem negative_value_rank_integral {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (ν : Measure (Board m n))
    (hinv : ∀ (r : Fin m → Bool) (c : Fin n → Bool), MeasurePreserving (flipBoard r c) ν ν) :
    (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ n * ν ((RectangularBand.boardValue hm hn) ⁻¹' Iio 0)) =
      ∫⁻ b, ((gameRankSum b).toNat : ℝ≥0∞) ∂ν := by
  classical
  let S := (RectangularBand.boardValue hm hn) ⁻¹' Iio 0
  have hS : MeasurableSet S := (RectangularBand.measurable_boardValue hm hn) measurableSet_Iio
  let D := fun (r : Fin m → Bool) (c : Fin n → Bool) => flipBoard r c ⁻¹' S
  have hD (r c) : MeasurableSet (D r c) := (hinv r c).measurable hS
  let F := fun (r : Fin m → Bool) (c : Fin n → Bool) => (D r c).indicator (fun _ => (1 : ℝ≥0∞))
  have hmeas (r c) : Measurable (F r c) := measurable_const.indicator (hD r c)
  have hpoint (b : Board m n) : (∑ r, ∑ c, F r c b) = ((gameRankSum b).toNat : ℝ≥0∞) := by
    let m : ℕ := ∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      if RectangularBand.boardValue hm hn (flipBoard r c b) < 0 then 1 else 0
    have e : (m : ℤ) = gameRankSum b := by
      simpa [m, apply_ite] using signed_board_count hm hn b
    rw [← e, Int.toNat_natCast]
    simp [m, F, D, S, Set.indicator_apply, apply_ite]
  rw [← lintegral_congr hpoint, lintegral_finset_sum _ (fun r _ => Finset.measurable_sum _ (fun c _ => hmeas r c))]
  have hrow (r : Fin m → Bool) : (∫⁻ b, ∑ c, F r c b ∂ν) = (2 : ℝ≥0∞)^n * ν S := by
    rw [lintegral_finset_sum _ (fun c _ => hmeas r c)]
    have hh (c) : (∫⁻ b, F r c b ∂ν) = ν S :=
      (lintegral_indicator_one (hD r c)).trans ((hinv r c).measure_preimage hS.nullMeasurableSet)
    simp [hh, Fintype.card_fun, nsmul_eq_mul]
  simp [hrow,Fintype.card_fun,nsmul_eq_mul,S]

theorem iid_negative_value_rank_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ n * iid μ m n ((RectangularBand.boardValue hm hn) ⁻¹' Iio 0)) =
      ∫⁻ b, ((gameRankSum b).toNat : ℝ≥0∞) ∂(iid μ m n) :=
  negative_value_rank_integral hm hn _ (iid_preserves_flipBoard μ hsymm)


private def maskEquiv (m n : ℕ) :
    Finset (Fin m) × Finset (Fin n) ≃ Finset (Fin m ⊕ Fin n) :=
  (Equiv.prodCongr (Equiv.refl _) {
    toFun := fun J => Jᶜ, invFun := fun J => Jᶜ,
    left_inv := compl_compl, right_inv := compl_compl }).trans Finset.sumEquiv.toEquiv.symm

private theorem sum_by_size (m n : ℕ) (f : ℕ → ℤ) :
    (∑ I : Finset (Fin m), ∑ J : Finset (Fin n), f (I.card + (n - J.card))) =
      ∑ k ∈ Finset.range (m+n+1), ((m+n).choose k : ℤ) * f k := by
  classical
  have h (x : Finset (Fin m) × Finset (Fin n)) :
      (maskEquiv m n x).card = x.1.card + (n - x.2.card) := by
    change (x.1.disjSum x.2ᶜ).card = _
    simp [Finset.card_compl]
  rw [← Fintype.sum_prod_type (fun x : Finset (Fin m) × Finset (Fin n) =>
    f (x.1.card + (n - x.2.card)))]
  simp_rw [← h]
  rw [(maskEquiv m n).sum_comp (fun s => f s.card)]
  have e := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin m ⊕ Fin n)))
  simpa [nsmul_eq_mul] using e

private theorem pascal_weights (N : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range (N+2), ((N+1).choose k : ℤ) * f k) =
      ∑ k ∈ Finset.range (N+1), (N.choose k : ℤ) * (f k + f (k+1)) := by
  have shifted : (∑ k ∈ Finset.range (N+1), (N.choose (k+1) : ℤ) * f (k+1)) + f 0 =
      ∑ k ∈ Finset.range (N+1), (N.choose k : ℤ) * f k := by
    have h := Finset.sum_range_succ' (fun k => (N.choose k : ℤ)* f k) (N+1)
    rw [Finset.sum_range_succ] at h
    simpa using h.symm
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul, mul_add]
  linarith

/-- The signed-rank sum for a generic rectangular board is the central
hyperplane count for m+n forms in dimension n. -/
theorem generic_rank_sum {m n : ℕ} (hn : 0 < n) (b : Board m n)
    (hfull : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      min I.card J.card = (selectedMatrix b I J).rank) :
    gameRankSum b = 2 * ∑ k ∈ Finset.range n, ((m+n-1).choose k : ℤ) := by
  classical
  let f := fun k : ℕ => (-1 : ℤ)^(k-n)
  rw [gameRankSum_submatrices]
  have hexp (I : Finset (Fin m)) (J : Finset (Fin n)) :
      (-1 : ℤ)^(I.card - (selectedMatrix b I J).rank) = f (I.card + (n-J.card)) := by
    rw [← hfull I J]
    have hj : J.card ≤ n := by simpa using J.card_le_univ
    dsimp [f]
    congr 1
    omega
  change (∑ I, ∑ J, (-1 : ℤ)^(I.card - (selectedMatrix b I J).rank)) = _
  simp_rw [hexp]
  rw [sum_by_size]
  obtain ⟨N,hN⟩ : ∃ N, m+n = N+1 := ⟨m+n-1, by omega⟩
  rw [hN]
  simp only [Nat.add_sub_cancel]
  rw [pascal_weights]
  have step (k : ℕ) : f k + f (k+1) = if k < n then (2 : ℤ) else 0 := by
    by_cases h : k < n
    · simp [f, h, Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (show k+1 ≤ n by omega)]
    · have he : k+1-n = k-n+1 := by omega
      simp [f, h, he, pow_succ]
  simp_rw [step, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have he : (Finset.range (N+1)).filter (fun k => k < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem iid_select (μ : Measure ℝ) [IsProbabilityMeasure μ] {m n k l : ℕ}
    (r : Fin k ↪ Fin m) (c : Fin l ↪ Fin n) :
    MeasurePreserving (fun (b : Board m n) (j : Fin l) (i : Fin k) => b (c j) (r i))
      (iid μ m n) (iid μ k l) :=
  (measurePreserving_pi _ _ (fun _ : Fin l => TieRates.iid_restrict μ r)).comp
    (TieRates.iid_restrict (Measure.pi fun _ : Fin m => μ) c)

theorem iid_full_rank (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (m n : ℕ) :
    ∀ᵐ b ∂iid μ m n, ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      min I.card J.card = (selectedMatrix b I J).rank := by
  classical
  apply ae_all_iff.mpr
  intro I
  apply ae_all_iff.mpr
  intro J
  let k := min I.card J.card
  let r : Fin k ↪ I := TieRates.pick I (min_le_left ..)
  let c : Fin k ↪ J := TieRates.pick J (min_le_right ..)
  let r' : Fin k ↪ Fin m := r.trans ⟨Subtype.val, Subtype.val_injective⟩
  let c' : Fin k ↪ Fin n := c.trans ⟨Subtype.val, Subtype.val_injective⟩
  have h := (iid_select μ r' c').quasiMeasurePreserving.ae (AtomlessValue.iid_atomless_nonsingular μ k)
  filter_upwards [h] with b hb
  let M : Matrix (Fin k) (Fin k) ℝ := fun j i => b (c' j) (r' i)
  have hdet : M.det ≠ 0 := hb
  have hfull := Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  have hh := TieRates.rank_subblock (selectedMatrix b I J) r c
  change M.transpose.rank ≤ _ at hh
  rw [Matrix.rank_transpose,hfull,Fintype.card_fin] at hh
  apply le_antisymm hh
  exact le_min (by simpa using (selectedMatrix b I J).rank_le_card_height)
    (by simpa using (selectedMatrix b I J).rank_le_card_width)

/-- Exact Cover probability, in unnormalized form, for any atomless
symmetric iid law, including a singular continuous law. -/
theorem iid_negative_cover (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (2 : ℝ≥0∞)^m * (2^n * iid μ m n ((RectangularBand.boardValue hm hn) ⁻¹' Iio 0)) =
      ((2 * ∑ k ∈ Finset.range n, (m+n-1).choose k : ℕ) : ℝ≥0∞) := by
  rw [iid_negative_value_rank_integral μ hsymm hm hn]
  let K := 2 * ∑ k ∈ Finset.range n, (m+n-1).choose k
  have h : ∀ᵐ b ∂iid μ m n, ((gameRankSum b).toNat : ℝ≥0∞) = (K : ℝ≥0∞) := by
    filter_upwards [iid_full_rank μ m n] with b hb
    have e : gameRankSum b = (K : ℤ) := by
      simpa [K] using generic_rank_sum hn b hb
    rw [e,Int.toNat_natCast]
  rw [lintegral_congr_ae h,lintegral_const,measure_univ,mul_one]

private def reflected {m n : ℕ} (b : Board m n) : Board n m := fun j i => -b i j

private theorem reflected_value {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    RectangularBand.boardValue hn hm (reflected b) = -RectangularBand.boardValue hm hn b := by
  obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hm hn b
  obtain ⟨p',q',hp',hq'⟩ := RectangularBand.boardValue_spec hn hm (reflected b)
  apply saddle_value_unique hp' hq' (p' := q) (q' := p)
  · refine ⟨hq.1,fun j => ?_⟩
    simpa [reflected,colPay,rowPay,mul_neg,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hq.2 j)
  · refine ⟨hp.1,fun i => ?_⟩
    simpa [reflected,colPay,rowPay,neg_mul,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hp.2 i)

theorem iid_reflected (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) (m n : ℕ) :
    MeasurePreserving (reflected (m := m) (n := n)) (iid μ m n) (iid μ n m) := by
  let r := Fin.castLEEmb (Nat.le_add_right m n)
  let c := Fin.castLEEmb (Nat.le_add_left n m)
  let π := fun (b : Board (m+n) (m+n)) (j : Fin n) (i : Fin m) => b (c j) (r i)
  have hπ : MeasurePreserving π (iid μ (m+n) (m+n)) (iid μ m n) := iid_select μ r c
  have hrefl : Measurable (reflected (m := m) (n := n)) := by unfold reflected; fun_prop
  have comp := (iid_select μ c r).comp (AtomlessValue.reflected_iid μ hsymm (m+n))
  refine ⟨hrefl,?_⟩
  rw [← hπ.map_eq, Measure.map_map hrefl hπ.measurable]
  exact comp.map_eq

theorem iid_positive_cover (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (2 : ℝ≥0∞)^m * (2^n * iid μ m n ((RectangularBand.boardValue hm hn) ⁻¹' Ioi 0)) =
      ((2 * ∑ k ∈ Finset.range m, (m+n-1).choose k : ℕ) : ℝ≥0∞) := by
  let S := (RectangularBand.boardValue hn hm) ⁻¹' Iio 0
  have he : (RectangularBand.boardValue hm hn) ⁻¹' Ioi 0 = reflected ⁻¹' S := by
    ext b
    simp [S,reflected_value]
  rw [he,(iid_reflected μ hsymm m n).measure_preimage
    ((RectangularBand.measurable_boardValue hn hm) measurableSet_Iio).nullMeasurableSet]
  rw [mul_left_comm, Nat.add_comm m n]
  exact iid_negative_cover μ hsymm hn hm

end GameUniqueness.RectangularCover
