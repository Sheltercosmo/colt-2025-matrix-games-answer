import MatrixGames.RectangularTieDecay

/-! A deficient rectangular block remains deficient in a square
completion of its longer side. This removes the need to bound rank growth
one column at a time in the upper exponential transform. -/
namespace GameUniqueness.SharpTieUpper
open MeasureTheory Set Real Finset RectangularBand RectangularTie
open scoped Classical ENNReal BigOperators

private theorem full_rows {i j : ℕ} {A : Matrix (Fin i) (Fin j) ℝ}
    (h : LinearIndependent ℝ A.row) : A.rank=i := by
  rw [A.rank_eq_finrank_span_row]
  symm
  simpa only [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Set.finrank] using h

theorem rectangle_le_square (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : ℕ) :
    iid μ i j {b | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} ≤
      iidColumns μ (max i j) (TieRates.singular _) := by
  let E := {b : Board i j | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ)<min i j}
  have hm : MeasurableSet E := RectangularDefect.rank_defect_measurable i j
  rcases le_total j i with h|h
  · rw [max_eq_left h]
    let e := Fin.castLEEmb h
    have p := RectangularCover.iid_select μ (Function.Embedding.refl (Fin i)) e
    rw [← p.measure_preimage hm.nullMeasurableSet]
    apply measure_mono
    intro A hd
    by_contra det
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (show Matrix.det A≠0 from det).isUnit
    have rows := (Matrix.linearIndependent_rows_iff_isUnit.mpr unit).comp e e.injective
    have rk := full_rows (A:=fun j i => A (e j) i) rows
    change Matrix.rank (fun (j : Fin j) (i : Fin i) => A (e j) i)<min i j at hd
    rw [rk,min_eq_right h] at hd
    exact (lt_irrefl _ hd)
  · rw [max_eq_right h]
    let e := Fin.castLEEmb h
    have p := RectangularCover.iid_select μ e (Function.Embedding.refl (Fin j))
    rw [← p.measure_preimage hm.nullMeasurableSet]
    apply measure_mono
    intro A hd
    by_contra det
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (show Matrix.det A≠0 from det).isUnit
    have cols := (Matrix.linearIndependent_cols_iff_isUnit.mpr unit).comp e e.injective
    let W : Matrix (Fin j) (Fin i) ℝ := fun j i => A j (e i)
    have rk := full_rows (A:=W.transpose) cols
    change W.rank<min i j at hd
    rw [Matrix.rank_transpose] at rk
    rw [rk,min_eq_left h] at hd
    exact (lt_irrefl _ hd)

private theorem mask_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    MeasurableSet {b : Board m n | (RankGame.selectedMatrix b I J).rank < min I.card J.card} ∧
    iid μ m n {b | (RankGame.selectedMatrix b I J).rank < min I.card J.card} ≤
      iidColumns μ (max I.card J.card) (TieRates.singular _) := by
  let ri := I.equivFin.symm
  let cj := J.equivFin.symm
  let e := ri.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let f := cj.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let cut := fun (A : Board m n) (j : Fin J.card) (i : Fin I.card) => A (f j) (e i)
  have p : MeasurePreserving cut (iid μ m n) (iid μ I.card J.card) := RectangularCover.iid_select μ e f
  let E := {B : Board I.card J.card | Matrix.rank (B : Matrix (Fin J.card) (Fin I.card) ℝ)<min I.card J.card}
  have eqn : {b : Board m n | (RankGame.selectedMatrix b I J).rank < min I.card J.card} = cut ⁻¹' E := by
    ext b
    have r : Matrix.rank (cut b : Matrix (Fin J.card) (Fin I.card) ℝ)=(RankGame.selectedMatrix b I J).rank :=
      (Matrix.rank_transpose _).symm.trans (Matrix.rank_submatrix (RankGame.selectedMatrix b I J) ri cj)
    change _ < min I.card J.card ↔ Matrix.rank (cut b : Matrix _ _ ℝ)<min I.card J.card
    rw [r]
  rw [eqn]
  have hm := RectangularDefect.rank_defect_measurable I.card J.card
  exact ⟨p.measurable hm,(p.measure_preimage hm.nullMeasurableSet).le.trans (rectangle_le_square μ I.card J.card)⟩

/-- A nonasymptotic upper bound with the rectangular exponents averaging
to the sharp square transform whenever a sharp singularity bound is known. -/
theorem transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {C b : ℝ}
    (hC : 0≤C) (hb : 0≤b) (h1 : b≤1)
    (sing : ∀ k : ℕ, (iidColumns μ k).real (TieRates.singular k) ≤ C*b^k)
    {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    (iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} ≤
      4*C*((1+sqrt b)/2)^m*((1+sqrt b)/2)^n := by
  classical
  let P := iid μ m n
  let E := fun (I : Finset (Fin m)) (J : Finset (Fin n)) =>
    {A : Board m n | (RankGame.selectedMatrix A I J).rank < min I.card J.card}
  let g := fun I J => (E I J).indicator (fun _ => (4:ℝ≥0∞))
  have meas I J : Measurable (g I J) := measurable_const.indicator (mask_bound μ I J).1
  have top := iid_tie_rank_parity μ sym hm hn
  have raw : (2:ℝ≥0∞)^m*(2^n*P {A | RectangularBand.boardValue hm hn A=0}) ≤
      ∫⁻ A, ∑ I, ∑ J, g I J A ∂P := by
    rw [top]
    apply lintegral_mono
    intro A
    apply sum_le_sum
    intro I _
    apply sum_le_sum
    intro J _
    by_cases h : oddDefect A I J
    · have hE : A∈E I J := by
        have e := h.2
        change (RankGame.selectedMatrix A I J).rank < min I.card J.card
        omega
      simp [h,g,hE]
    · simp [h]
  rw [lintegral_finset_sum _ (fun I _ => Finset.measurable_sum _ (fun J _ => meas I J))] at raw
  simp_rw [lintegral_finset_sum _ (fun J _ => meas _ J)] at raw
  have each I J : (∫⁻ A, g I J A ∂P)=4*P (E I J) := lintegral_indicator_const (mask_bound μ I J).1 4
  simp_rw [each,←Finset.mul_sum] at raw
  have f I J : P (E I J)≠∞ := measure_ne_top _ _
  have finite : (4:ℝ≥0∞)*(∑ I, ∑ J, P (E I J)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.mpr (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => f I J)))
  have q := ENNReal.toReal_mono finite raw
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => f I J)),ENNReal.toReal_sum (fun J _ => f _ J)] at q
  have bound (I : Finset (Fin m)) (J : Finset (Fin n)) : (P (E I J)).toReal ≤ C*(sqrt b)^I.card*(sqrt b)^J.card := by
    have nf (k : ℕ) : iidColumns μ k (TieRates.singular k) ≠ ∞ := by
      letI : IsProbabilityMeasure (iidColumns μ k) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
      exact measure_ne_top _ _
    have r := (ENNReal.toReal_mono (nf _) (mask_bound μ I J).2).trans (sing _)
    have powb : b^(max I.card J.card)=(sqrt b)^(max I.card J.card+max I.card J.card) := by rw [pow_add,←sq,pow_right_comm,sq_sqrt hb]
    apply r.trans
    rw [powb,mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sqrt_nonneg b) (sqrt_le_one.mpr h1) (by omega)) hC
  have U := q.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun I _ => sum_le_sum fun J _ => bound I J) (by norm_num))
  simp only [←Finset.mul_sum,TieRates.weighted_subset_sum] at U
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^n) _ (by positivity)
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^m) _ (by positivity)
  apply U.trans_eq
  rw [←Finset.sum_mul,←Finset.mul_sum,TieRates.weighted_subset_sum]
  rw [div_pow,div_pow]
  field_simp
  ring

/-- Uniform over all aspect ratios, including a fixed shorter side. -/
theorem exponential_sum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hv : 0<∫ x : ℝ, x^2 ∂μ) :
    ∃ d>0, ∃ D>0, ∀ (m n : ℕ) (hm : 0<m) (hn : 0<n),
      (iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} ≤
        D*exp (-d*((m:ℝ)+n)) := by
  obtain ⟨c,hc,C,hC,H⟩ := ZeroValueDecay.singularity μ sym h₂ hv
  let b := exp (-c)
  have hb : 0<b := exp_pos _
  have ht : b<1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have sing (k : ℕ) : (iidColumns μ k).real (TieRates.singular k) ≤ C*b^k := by
    simpa only [b,←Real.exp_nat_mul,mul_comm (k:ℝ)] using H k
  let a := (1+sqrt b)/2
  have ha : 0<a := by dsimp [a]; positivity
  have hl : a<1 := by
    have h : sqrt b < 1 := by simpa using Real.sqrt_lt_sqrt hb.le ht
    dsimp [a]
    linarith
  refine ⟨-log a,neg_pos.mpr (Real.log_neg ha hl),4*C,by positivity,fun m n hm hn => ?_⟩
  apply (transfer μ sym hC.le hb.le ht.le sing hm hn).trans_eq
  change 4*C*a^m*a^n = 4*C*exp (- -log a*((m:ℝ)+n))
  rw [neg_neg,mul_add,Real.exp_add,mul_comm (log a) (m:ℝ),mul_comm (log a) (n:ℝ),
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log ha]
  ring

end GameUniqueness.SharpTieUpper
