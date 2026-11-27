import MatrixGames.RectangularCoverFormula
import MatrixGames.RectangularRankDefect
import MatrixGames.BinomialMaskWindow

/-! A rectangular rank bound for iid submatrices suffices for vanishing
ties. The original square board and all mask weights are retained. -/
namespace GameUniqueness.TieDecay
open Set Filter MeasureTheory RankGame
open scoped BigOperators ENNReal Classical Topology

def deficient (i j : ℕ) : Set (RectangularBand.Board i j) :=
  {b | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j}

private noncomputable def cut {n : ℕ} (I J : Finset (Fin n)) (b : Board n) :
    RectangularBand.Board I.card J.card :=
  fun j i => b (J.equivFin.symm j).1 (I.equivFin.symm i).1

private theorem cut_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (I J : Finset (Fin n)) : MeasurePreserving (cut I J) (iidColumns μ n)
      (RectangularBand.iid μ I.card J.card) :=
  RectangularCover.iid_select μ
    (I.equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
    (J.equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)

private theorem cut_defect {n : ℕ} (b : Board n) (I J : Finset (Fin n))
    (h : oddDefect b I J) : cut I J b ∈ deficient I.card J.card := by
  have he : (cut I J b : Matrix (Fin J.card) (Fin I.card) ℝ) =
      (selectedMatrix b I J).transpose.submatrix J.equivFin.symm I.equivFin.symm := rfl
  change Matrix.rank (cut I J b : Matrix (Fin J.card) (Fin I.card) ℝ) < _
  rw [he, Matrix.rank_submatrix, Matrix.rank_transpose]
  have h' := h.2
  omega

/-- Exact parity counts imply this inequality without any rank hypothesis.
The two subset choices are uniform and independent; each board has the
original product measure. -/
theorem tie_le_rectangular_average (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n) :
    (4:ℝ)^n * (iidColumns μ n).real {b | boardValue hn b = 0} ≤
      4 * ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        (RectangularBand.iid μ I.card J.card).real (deficient I.card J.card) := by
  let P := iidColumns μ n
  haveI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  let D := fun (I J : Finset (Fin n)) => deficient I.card J.card
  let η := fun (I J : Finset (Fin n)) => RectangularBand.iid μ I.card J.card
  let E := fun (I J : Finset (Fin n)) => (cut I J) ⁻¹' toMeasurable (η I J) (D I J)
  have hm (I J) : MeasurableSet (E I J) :=
    (cut_preserving μ I J).measurable (measurableSet_toMeasurable ..)
  let g := fun (I J : Finset (Fin n)) => (E I J).indicator (fun _ => (4:ℝ≥0∞))
  have hg (I J) : Measurable (g I J) := measurable_const.indicator (hm I J)
  have h := iid_tie_rank_parity μ sym hn
  have H : (2:ℝ≥0∞)^n * (2^n * P {b | boardValue hn b = 0}) ≤
      ∫⁻ b, ∑ I, ∑ J, g I J b ∂P := by
    rw [h]
    apply lintegral_mono
    intro b
    apply Finset.sum_le_sum
    intro I _
    apply Finset.sum_le_sum
    intro J _
    by_cases hd : oddDefect b I J
    · have he : b ∈ E I J := subset_toMeasurable (η I J) (D I J) (cut_defect b I J hd)
      simp [g,he,hd]
    · simp [hd]
  rw [lintegral_finset_sum _ (fun I _ => Finset.measurable_sum _ (fun J _ => hg I J))] at H
  simp_rw [lintegral_finset_sum _ (fun J _ => hg _ J)] at H
  have he (I J) : (∫⁻ b, g I J b ∂P) = 4*(η I J) (D I J) := by
    rw [show (∫⁻ b, g I J b ∂P) = 4 * P (E I J) from lintegral_indicator_const (hm I J) 4]
    change 4 * P ((cut I J) ⁻¹' toMeasurable _ _) = _
    rw [(cut_preserving μ I J).measure_preimage (measurableSet_toMeasurable ..).nullMeasurableSet,
      measure_toMeasurable]
  simp_rw [he,← Finset.mul_sum] at H
  have hf (I J) : (η I J) (D I J) ≠ ∞ := measure_ne_top (RectangularBand.iid μ I.card J.card) _
  have Hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (4:ℝ≥0∞) ≠ ∞)
    (ENNReal.sum_ne_top.mpr (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => hf I J)))) H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => hf I J)),
    ENNReal.toReal_sum (fun J _ => hf _ J)] at Hreal
  have pows : (2:ℝ)^n * 2^n = 4^n := by rw [←mul_pow]; norm_num
  simpa only [← mul_assoc,pows] using Hreal

theorem real_defect (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ≥0∞} (hq : q < 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ q) (i j : ℕ) :
    (RectangularBand.iid μ i j).real (deficient i j) ≤
      q.toReal^(max i j - min i j + 1)/(1-q.toReal) := by
  have h := RectangularDefect.rectangular_rank_bound μ q hq atoms i j
  have hf : q^(max i j-min i j+1)/(1-q) ≠ ∞ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hq.ne_top)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')
  simpa only [ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hq.le ENNReal.one_ne_top,ENNReal.toReal_one] using ENNReal.toReal_mono hf h

/-- Split the two independent Bernoulli masks according to the difference
in their sizes; far masks cost at most a rectangular geometric tail. -/
theorem tie_window (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {q : ℝ≥0∞} (hq : q < 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ q) {n : ℕ} (hn : 0 < n) (K : ℕ) :
    (iidColumns μ n).real {b | boardValue hn b = 0} ≤
      4*((∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        if max I.card J.card - min I.card J.card ≤ K then (1:ℝ) else 0)/(4:ℝ)^n +
        q.toReal^K/(1-q.toReal)) := by
  let cost := q.toReal^K/(1-q.toReal)
  have hqr : q.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hq.ne_top ENNReal.one_ne_top).mpr hq
  have hc : 0 ≤ cost := div_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (sub_pos.mpr hqr).le
  let near := fun (I J : Finset (Fin n)) => if max I.card J.card-min I.card J.card ≤ K then (1:ℝ) else 0
  have hterm (I J : Finset (Fin n)) :
      (RectangularBand.iid μ I.card J.card).real (deficient I.card J.card) ≤ near I J + cost := by
    let P := RectangularBand.iid μ I.card J.card
    by_cases H : max I.card J.card-min I.card J.card ≤ K
    · rw [show near I J = 1 from if_pos H]
      exact (measureReal_le_one (μ := P)).trans (le_add_of_nonneg_right hc)
    · rw [show near I J = 0 from if_neg H,zero_add]
      exact (real_defect μ hq atoms I.card J.card).trans (div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one ENNReal.toReal_nonneg hqr.le (by omega)) (sub_pos.mpr hqr).le)
  have H := (tie_le_rectangular_average μ sym hn).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun I _ => Finset.sum_le_sum (fun J _ => hterm I J)) (by norm_num))
  have hh : (∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (near I J + cost)) =
      (∑ I, ∑ J, near I J) + (4:ℝ)^n*cost := by
    simp [Finset.sum_add_distrib,nsmul_eq_mul,← mul_assoc,← mul_pow]
    norm_num
  rw [hh] at H
  change _ ≤ 4*((∑ I, ∑ J, near I J)/(4:ℝ)^n + cost)
  apply le_of_mul_le_mul_left (a := (4:ℝ)^n) _ (by positivity)
  apply H.trans_eq
  field_simp
  ring

/-- Weighted subset form, useful for quantitative rates by gap summation. -/
theorem tie_weighted_gap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {q : ℝ≥0∞} (hq : q < 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ q) {n : ℕ} (hn : 0 < n) :
    (iidColumns μ n).real {b | boardValue hn b = 0} ≤
      4/(1-q.toReal) * ((∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        q.toReal^(max I.card J.card - min I.card J.card))/(4:ℝ)^n) := by
  have qr : q.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hq.ne_top ENNReal.one_ne_top).mpr hq
  have hh (I J : Finset (Fin n)) :
      (RectangularBand.iid μ I.card J.card).real (deficient I.card J.card) ≤
      q.toReal^(max I.card J.card-min I.card J.card)/(1-q.toReal) :=
    (real_defect μ hq atoms _ _).trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one ENNReal.toReal_nonneg qr.le (Nat.le_succ _)) (sub_pos.mpr qr).le)
  have H := (tie_le_rectangular_average μ sym hn).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hh I J) (by norm_num))
  simp_rw [← Finset.sum_div] at H
  apply le_of_mul_le_mul_left (a := (4:ℝ)^n) _ (by positivity)
  apply H.trans_eq
  field_simp [(sub_pos.mpr qr).ne', pow_ne_zero n (by norm_num : (4:ℝ) ≠ 0)]
  ring

/-- Every fixed nonzero symmetric iid law has vanishing tie probability.
This includes finite and countable atomic laws and requires no moments. -/
theorem iid_tie_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0) :
    Tendsto (fun n : ℕ => (iidColumns μ (n+1)).real
      {b | boardValue (Nat.zero_lt_succ n) b = 0}) atTop (𝓝 0) := by
  obtain ⟨hq,atoms⟩ := RectangularDefect.symmetric_atom_ceiling μ sym nonzero
  let q : ℝ≥0∞ := max (μ {0}) (1/2)
  have qr : q.toReal < 1 := by simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal (show q ≠ ∞ from hq.ne_top) ENNReal.one_ne_top).mpr hq
  have hpow : Tendsto (fun K : ℕ => q.toReal^K/(1-q.toReal)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg qr).div_const (1-q.toReal)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : (0:ℝ) < ε/8 := by positivity
  obtain ⟨K,hK⟩ := (hpow.eventually_lt_const he).exists
  have hwin := (BinomialWindow.near_fraction_tendsto K).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hwin.eventually_lt_const he] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have H := tie_window μ sym hq atoms (Nat.zero_lt_succ n) K
  dsimp only [Function.comp_apply] at hn
  change q.toReal^K/(1-q.toReal) < ε/8 at hK
  change _ ≤ 4*(_ + q.toReal^K/(1-q.toReal)) at H
  apply H.trans_lt
  exact (mul_lt_mul_of_pos_left (add_lt_add hn hK) (by norm_num : (0:ℝ) < 4)).trans_eq (by ring)

end GameUniqueness.TieDecay
