import MatrixGames.CentralProjectionDistribution

/-! From the normalized shape of simplex vectors to the fresh-action
distribution at a deterministic game-value threshold, in the original units. -/
namespace GameUniqueness.StrategyThreshold
open MeasureTheory Filter ProbabilityTheory Real Set
open scoped ENNReal Topology

theorem mean_error {n : ℕ} (b : Fin n → ℝ) (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P]
    (idx : ∀ j : Fin n, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹)
    (gauss : P.map Prod.snd = gaussianReal 0 1) :
    |(∑ i, b i)/n - 1/sqrt π| ≤ ∫ w, |b w.1-sqrt 2*max w.2 0| ∂P := by
  let g := fun z : ℝ => sqrt 2*max z 0
  have hm : Measurable b := Measurable.of_discrete
  have gm : Measurable g := by dsimp [g]; fun_prop
  have gi : Integrable g (gaussianReal 0 1) := Integrable.of_integral_ne_zero (by
    change (∫ z, sqrt 2*max z 0 ∂gaussianReal 0 1) ≠ 0
    rw [Shape.gaussian_direction_mean]; positivity)
  have pz : MeasurePreserving Prod.snd P (gaussianReal 0 1) := ⟨measurable_snd,gauss⟩
  have pi : MeasurePreserving Prod.fst P (P.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have xi := (pi.integrable_comp hm.aestronglyMeasurable).2 Integrable.of_finite
  have zi := (pz.integrable_comp gm.aestronglyMeasurable).2 gi
  have X : (∫ w : Fin n × ℝ, b w.1 ∂P) = (∑ i, b i)/n := by
    rw [←integral_map (f := b) measurable_fst.aemeasurable hm.aestronglyMeasurable,
      integral_fintype _ Integrable.of_finite]
    simp only [idx,smul_eq_mul,←Finset.mul_sum,div_eq_inv_mul]
  have Z : (∫ w : Fin n × ℝ, g w.2 ∂P) = 1/sqrt π := by
    rw [←integral_map (f := g) measurable_snd.aemeasurable gm.aestronglyMeasurable,gauss]
    exact Shape.gaussian_direction_mean
  have xi' : Integrable (fun t : Fin n × ℝ => b t.1) P := xi
  have zi' : Integrable (fun t : Fin n × ℝ => g t.2) P := zi
  rw [←X,←Z,←integral_sub xi' zi',←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem cdf_rescale (μ : Measure ℝ) {N : ℕ} (hn : 0<N) (u : Fin N → ℝ)
    (mass : 0 < ∑ i, u i) (y : ℝ) :
    (WeightedChar.projectionLaw μ (fun j => u j/(∑ i, u i))).real (Iic (y/N)) =
      (WeightedChar.projectionLaw μ (fun j => sqrt N*u j)).real
        (Iic (y*((∑ j, sqrt N*u j)/N))) := by
  unfold WeightedChar.projectionLaw Measure.real
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext r
  change (∑ j, u j/(∑ i, u i)*r j) ≤ y/N ↔ (∑ j, (sqrt N*u j)*r j) ≤ y*((∑ j, sqrt N*u j)/N)
  simp only [←Finset.mul_sum,mul_assoc,div_mul_eq_mul_div,←Finset.sum_div]
  have hs : 0 < sqrt N := sqrt_pos.mpr (by exact_mod_cast hn)
  rw [div_le_iff₀ mass]
  constructor
  · intro H
    exact (mul_le_mul_of_nonneg_left H hs.le).trans_eq (by ring)
  · intro H
    apply le_of_mul_le_mul_left _ hs
    exact H.trans_eq (by ring)

/-- Sequences may follow arbitrary growing dimensions. Unit directions v
are converted to simplex weights by their positive coordinate sum. -/
theorem pass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ)
    (N : ℕ → ℕ) (grow : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (mass : ∀ n, 0 < ∑ j, v n j)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n:ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ t, |sqrt (N n)*v n t.1-sqrt 2*max t.2 0| ∂P n) atTop (𝓝 0))
    (y : ℝ) :
    Tendsto (fun n => sqrt (N n)*((WeightedChar.projectionLaw μ (fun j => v n j/(∑ i, v n i))).real
      (Iic (y/N n))-1/2)) atTop (𝓝 ((y/sqrt π)*gaussianPDFReal 0 ⟨_,hV.le⟩ 0)) := by
  let b := fun n (j : Fin (N n)) => sqrt (N n)*v n j
  let m := fun n => (∑ j, b n j)/(N n)
  let f := gaussianPDFReal 0 ⟨_,hV.le⟩ 0
  have ml : Tendsto m atTop (𝓝 (1/sqrt π)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) _ cost
    exact fun n => mean_error (b n) (P n) (idx n) (gauss n)
  have yl : Tendsto (fun n => y*m n) atTop (𝓝 (y*(1/sqrt π))) := ml.const_mul y
  let M := |y*(1/sqrt π)|+1
  have bounds : ∀ᶠ n in atTop, |y*m n| ≤ M := by
    have h := yl.abs.eventually_lt_const (show |y*(1/sqrt π)| < M by dsimp [M]; linarith)
    exact h.mono (fun n h => h.le)
  have e (n : ℕ) : (WeightedChar.projectionLaw μ (fun j => v n j/(∑ i, v n i))).real
      (Iic (y/N n)) = (WeightedChar.projectionLaw μ (b n)).real (Iic (y*m n)) :=
    cdf_rescale μ (hn n) _ (mass n) y
  have err : Tendsto (fun n => sqrt (N n)*((WeightedChar.projectionLaw μ (b n)).real (Iic (y*m n))-1/2)-y*m n*f)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have loc := CentralCDF.halfNormal_projection_pass_rates μ sym h₂ hV N grow hn v unit P idx gauss cost M (ε/2) (half_pos hε)
    filter_upwards [bounds,loc] with n hb hh
    rw [Real.dist_eq,sub_zero]
    exact ((hh _ hb).1).trans_lt (half_lt_self hε)
  simp_rw [e]
  have lim : Tendsto (fun n => y*m n*f) atTop (𝓝 (y*(1/sqrt π)*f)) := yl.mul_const f
  have H := err.add lim
  simpa only [sub_add_cancel,zero_add,←div_eq_mul_one_div] using H

end GameUniqueness.StrategyThreshold
