import MatrixGames.ValueDistributionFromShape

/-! At one fixed, sufficiently good shape tolerance, fresh-action CDFs
gain a definite amount on each unit step all the way out to sqrt N. -/
namespace GameUniqueness.ModerateShape
open MeasureTheory ProbabilityTheory Real Filter Set ValueFromShape ActualSupport ActualDeletion
open scoped Topology NNReal

private theorem projection_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (w : Fin N → ℝ) :
    IsProbabilityMeasure (WeightedChar.projectionLaw μ w) := by
  unfold WeightedChar.projectionLaw
  apply isProbabilityMeasure_map
  apply Measurable.aemeasurable
  fun_prop

private theorem density_lower (V : ℝ≥0) {x b : ℝ} (hx : 0≤x) (hb : x≤b) :
    gaussianPDFReal 0 V b ≤ gaussianPDFReal 0 V x := by
  simp only [gaussianPDFReal,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq' (by linarith) hb)) (by positivity)

private theorem cdf_increment (ν : Measure ℝ) [IsFiniteMeasure ν] {x y z L : ℝ}
    (hx : x<z) (hy : z+L≤y) (hxy : x≤y) :
    ν.real (Icc z (z+L)) ≤ ν.real (Iic y)-ν.real (Iic x) := by
  have sub : Iic x ∪ Icc z (z+L) ⊆ Iic y := by
    rintro u (h|h)
    · exact h.trans hxy
    · exact h.2.trans hy
  have h := measureReal_mono (μ := ν) sub
  have dis : Disjoint (Iic x) (Icc z (z+L)) := disjoint_left.mpr
    (fun u h k => (not_lt.mpr (k.1.trans h)) hx)
  rw [measureReal_union dis measurableSet_Icc] at h
  linarith

theorem uniform_increment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ) :
    ∃ κ>0, ∃ η>0, ∃ M : ℕ, ∀ N≥M, ∀ w : Fin N → ℝ, Close w η →
      ∀ x : ℝ, 0≤x → x≤sqrt N → κ ≤ centeredPass μ w (x+1)-centeredPass μ w x := by
  let m₀ := 1/sqrt π
  let L := m₀/8
  let U := 2*m₀+L
  let V : ℝ≥0 := ⟨_,hV.le⟩
  have hm₀ : 0<m₀ := by dsimp [m₀]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hV' : V≠0 := by
    intro h
    have H : (V:ℝ)=0 := by rw [h]; rfl
    exact hV.ne' H
  let κ := L*gaussianPDFReal 0 V U/2
  have hκ : 0<κ := half_pos (mul_pos hL (gaussianPDFReal_pos _ _ _ hV'))
  refine ⟨κ,hκ,?_⟩
  classical
  by_contra! Hbad
  have bad (n : ℕ) := Hbad (1/((n:ℝ)+1)) (by positivity) (n+1)
  choose N hN w hw x hx hxs poor using bad
  unfold Close at hw
  choose u P unit mass eqn idx gauss cost using hw
  let b := fun n (j : Fin (N n)) => sqrt (N n)*u n j
  let m := fun n => (∑ i, b n i)/(N n)
  let ν := fun n => WeightedChar.projectionLaw μ (b n)
  letI (n : ℕ) : IsProbabilityMeasure (ν n) := projection_probability μ (b n)
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hN n)) tendsto_id
  have cz := squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) cost
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ml : Tendsto m atTop (𝓝 m₀) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => StrategyThreshold.mean_error (b n) _ (idx n) (gauss n)) cz
  have loc := Projection.halfNormal_projection_interval_density μ sym h₂ hV N grow
    (fun n => (Nat.succ_pos n).trans_le (hN n)) u unit (fun n => (P n : Measure _)) idx gauss cz hL κ hκ
  have lo := ml.eventually_const_lt (show m₀/2 < m₀ by linarith)
  have hi := ml.eventually_lt_const (show m₀ < 2*m₀ by linarith)
  obtain ⟨n,hl,hm,hm'⟩ := (loc.and (lo.and hi)).exists
  let s := sqrt (N n:ℝ)
  have hs : 1≤s := by
    have nn : (1:ℝ)≤N n := by exact_mod_cast (show 1≤N n by have := hN n; omega)
    simpa [s] using Real.sqrt_le_sqrt nn
  have hs' : 0<s := zero_lt_one.trans_le hs
  let z := x n*m n+L
  have mm : 0 ≤ m n := by linarith
  have hz : 0≤z := add_nonneg (mul_nonneg (hx n) mm) hL.le
  have upper : z/s ≤ U := by
    apply (div_le_iff₀ hs').2
    have x1 := mul_le_mul (hxs n) hm'.le mm (by dsimp [s] at hs'; exact hs'.le)
    have x2 := mul_le_mul_of_nonneg_left hs hL.le
    dsimp [U,z]
    change x n*m n+L ≤ (2*m₀+L)*s
    change x n*m n ≤ s*(2*m₀) at x1
    nlinarith only [x1,x2]
  have low := density_lower V (div_nonneg hz hs'.le) upper
  have h := (abs_le.mp (hl z)).1
  change -κ ≤ s*(ν n).real (Icc z (z+L))-L*gaussianPDFReal 0 V (z/s) at h
  have lb : κ ≤ s*(ν n).real (Icc z (z+L)) := by
    have v := mul_le_mul_of_nonneg_left low hL.le
    dsimp [κ] at h ⊢
    linarith
  have diff := cdf_increment (ν n) (x := x n*m n) (y := (x n+1)*m n) (z := z) (L := L)
    (by dsimp [z]; linarith) (by dsimp [z,L] at *; linarith) (by linarith)
  have actual := poor n
  rw [eqn n] at actual
  simp only [centeredPass,StrategyThreshold.cdf_rescale μ ((Nat.succ_pos n).trans_le (hN n)) (u n) (mass n)] at actual
  change s*((ν n).real (Iic ((x n+1)*m n))-1/2)-s*((ν n).real (Iic (x n*m n))-1/2)<κ at actual
  linarith only [lb,mul_le_mul_of_nonneg_left diff hs'.le,actual]

theorem centered_signs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {N : ℕ} (hn : 0<N) (w : Fin N → ℝ) (t : ℝ) (ht : 0<t) :
    0 ≤ centeredPass μ w 0 ∧ centeredPass μ w (-t) ≤ 0 := by
  let ν := WeightedChar.projectionLaw μ w
  letI : IsProbabilityMeasure ν := projection_probability μ w
  have H := CentralCDF.cdf_symm ν (CentralCDF.projection_symmetric μ sym w) 0
  rw [neg_zero] at H
  have h := measureReal_mono (μ := ν) (Iio_subset_Iic_self (a := (0:ℝ)))
  have neg : -t/(N:ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by exact_mod_cast hn)
  have g := measureReal_mono (μ := ν) (Iic_subset_Iio.mpr neg)
  change 0 ≤ sqrt N*(ν.real (Iic (0/N))-1/2) ∧ sqrt N*(ν.real (Iic (-t/N))-1/2) ≤ 0
  rw [zero_div]
  exact ⟨mul_nonneg (sqrt_nonneg _) (by linarith),mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (by linarith)⟩

theorem positive_steps (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (w : Fin N → ℝ) {κ t : ℝ} (hk : 0<κ) (ht : 1≤t) (h0 : 0≤centeredPass μ w 0)
    (gain : ∀ x : ℝ, 0≤x → x≤t → κ ≤ centeredPass μ w (x+1)-centeredPass μ w x) :
    (κ/2)*t ≤ centeredPass μ w t := by
  letI : IsProbabilityMeasure (WeightedChar.projectionLaw μ w) := projection_probability μ w
  have mono : Monotone (centeredPass μ w) := by
    intro x y h
    unfold centeredPass
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact sub_le_sub_right (measureReal_mono (Iic_subset_Iic.mpr (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)))) _
  have incr (k : ℕ) (bound : (k:ℝ) ≤ t) : κ*k ≤ centeredPass μ w k := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.cast_succ] at bound ⊢
      have base := ih (by linarith)
      have step := gain (k:ℝ) (Nat.cast_nonneg _) (by linarith)
      linarith
  have ht0 := zero_le_one.trans ht
  have fl := Nat.floor_le ht0
  have ge : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff _).mpr ht
  have ge' : (1:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast ge
  have hbig : t ≤ 2*(⌊t⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one t,ge']
  exact (show κ/2*t ≤ κ*⌊t⌋₊ by nlinarith [mul_le_mul_of_nonneg_left hbig hk.le]).trans
    ((incr _ fl).trans (mono fl))

/-- One law-dependent fixed tolerance on the two strategy shapes ensures
a two-sided slope for every moderate threshold up to sqrt N simultaneously. -/
theorem board_slopes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ) :
    ∃ slope>0, ∃ η>0, ∃ M : ℕ, ∀ N≥M, 0<N → ∀ z : Flat N N,
      Close (Selector.q (readBoard z)) η → Close (Selector.p (readBoard z)) η →
      ∀ t : ℝ, 1≤t → t≤sqrt N →
        slope*t ≤ ScoreInversion.threshold μ z t ∧ ScoreInversion.threshold μ z (-t) ≤ -(slope*t) := by
  obtain ⟨κ,hκ,η,hη,M,gain⟩ := uniform_increment μ sym h₂ hV
  refine ⟨κ/2,half_pos hκ,η,hη,M,?_⟩
  intro N hM hN z qc pc t ht hb
  have lower (w : Fin N → ℝ) (good : Close w η) := positive_steps μ w hκ ht
    (centered_signs μ sym hN w t (zero_lt_one.trans_le ht)).1
    (fun _ hx₀ hx => gain N hM w good _ hx₀ (hx.trans hb))
  have p := centered_signs μ sym hN (Selector.p (readBoard z)) t (zero_lt_one.trans_le ht)
  have q := centered_signs μ sym hN (Selector.q (readBoard z)) t (zero_lt_one.trans_le ht)
  rw [ValueFromShape.threshold_eq μ sym,ValueFromShape.threshold_eq μ sym,neg_neg]
  exact ⟨by linarith only [lower _ qc,p.2],by linarith only [lower _ pc,q.2]⟩

end GameUniqueness.ModerateShape
