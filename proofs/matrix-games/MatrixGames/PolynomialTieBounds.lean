import MatrixGames.VanishingTieProbability

/-! Finite-size polynomial tie bounds obtained by retaining the extra factor
of the maximum atom in the rectangular rank estimate. -/
namespace GameUniqueness.TiePolynomial
open MeasureTheory
open scoped BigOperators ENNReal

theorem iid_tie_bound_of_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {q : ℝ≥0∞} (hq : q < 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ q) {n : ℕ} (hn : 0 < n) :
    (iidColumns μ n).real {b | boardValue hn b = 0} ≤
      8*q.toReal/((1-q.toReal)^2*Real.sqrt ((n:ℝ)+1)) := by
  let a := q.toReal
  let c := a/(1-a)
  have h₀ : 0 ≤ a := ENNReal.toReal_nonneg
  have h₁ : a < 1 := by simpa [a] using (ENNReal.toReal_lt_toReal hq.ne_top ENNReal.one_ne_top).mpr hq
  have hd : 0 < 1-a := sub_pos.mpr h₁
  have hc : 0 ≤ c := div_nonneg h₀ hd.le
  let gap := fun (I J : Finset (Fin n)) => max I.card J.card-min I.card J.card
  have hterm (I J : Finset (Fin n)) :
      (RectangularBand.iid μ I.card J.card).real (TieDecay.deficient I.card J.card) ≤ a^(gap I J)*c := by
    apply (TieDecay.real_defect μ hq atoms I.card J.card).trans_eq
    rw [pow_succ]; dsimp only [gap,c,a]; ring
  have H := (TieDecay.tie_le_rectangular_average μ sym hn).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hterm I J) (by norm_num))
  simp_rw [← Finset.sum_mul] at H
  have hsum := BinomialWindow.weighted_count n a h₀ h₁
  have hcentral := BinomialWindow.central_le n
  have hfour : 0 < (4:ℝ)^n := by positivity
  apply le_of_mul_le_mul_left (a := (4:ℝ)^n) _ hfour
  calc
    _ ≤ 4*((∑ I, ∑ J, a^(gap I J))*c) := H
    _ ≤ 4*(((2*n.centralBinom:ℝ)/(1-a))*c) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hc) (by norm_num)
    _ = (4:ℝ)^n*((8*a/(1-a)^2)*BinomialWindow.fraction n) := by
      unfold BinomialWindow.fraction c
      field_simp [hd.ne',hfour.ne']
      ring
    _ ≤ (4:ℝ)^n*((8*a/(1-a)^2)*(1/Real.sqrt ((n:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcentral (by positivity)) hfour.le
    _ = _ := by
      change _ = (4:ℝ)^n*(8*a/((1-a)^2*Real.sqrt ((n:ℝ)+1)))
      field_simp [hd.ne',(Real.sqrt_pos.mpr (by positivity : 0 < (n:ℝ)+1)).ne']

/-- For every nonzero symmetric iid law, at every positive dimension, use
the explicit real atom ceiling max(P(X=0),1/2). -/
theorem iid_tie_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0)
    {n : ℕ} (hn : 0 < n) :
    let a : ℝ := max (μ.real {0}) (1/2)
    (iidColumns μ n).real {b | boardValue hn b = 0} ≤
      8*a/((1-a)^2*Real.sqrt ((n:ℝ)+1)) := by
  obtain ⟨hq,atoms⟩ := RectangularDefect.symmetric_atom_ceiling μ sym nonzero
  have he : (max (μ {0}) (1/2 : ℝ≥0∞)).toReal = max (μ.real {0}) (1/2) := by
    rw [measureReal_def]
    have half : (1/2 : ℝ≥0∞).toReal = 1/2 := by norm_num [ENNReal.toReal_div]
    by_cases h : μ {0} ≤ (1/2:ℝ≥0∞)
    · have hr := ENNReal.toReal_mono (show (1/2:ℝ≥0∞) ≠ ∞ by norm_num) h
      rw [half] at hr
      rw [max_eq_right h,half,max_eq_right hr]
    · have hr := ENNReal.toReal_mono (measure_ne_top μ {0}) (le_of_not_ge h)
      rw [half] at hr
      rw [max_eq_left (le_of_not_ge h),max_eq_left hr]
  simpa only [he] using iid_tie_bound_of_atoms μ sym hq atoms hn

end GameUniqueness.TiePolynomial
