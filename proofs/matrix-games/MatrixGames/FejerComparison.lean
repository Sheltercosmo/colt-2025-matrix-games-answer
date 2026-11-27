import MatrixGames.FourierSmallBall
import MatrixGames.FejerSmoothing

/-! Stability of Fejér kernel averages in the finite-frequency L¹ distance
of the characteristic functions. -/
namespace GameUniqueness.FejerComparison
open MeasureTheory Set FourierSmallBall
open scoped BigOperators

private instance (R : ℝ) : IsFiniteMeasure (freq R) :=
  ⟨by simp [freq,Measure.restrict_apply_univ,Real.volume_Ioc]⟩

private theorem diff_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ) : ‖charFun μ t-charFun ν t‖ ≤ 2 :=
  (norm_sub_le ..).trans (by linarith [norm_charFun_le_one (μ := μ) t,norm_charFun_le_one (μ := ν) t])

/-- The difference of two Fejér averages, including all translations,
is bounded by the finite-band L¹ characteristic-function distance. -/
theorem fejer_mean_difference (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (z : ℝ) :
    |(∫ x, fejer R (x-z) ∂μ)-(∫ x, fejer R (x-z) ∂ν)| ≤
      R * ∫ t in Icc (-R) R, ‖charFun μ t-charFun ν t‖ := by
  let F := fun (ξ : Measure ℝ) (p : ℝ×ℝ) => phase (p.1-p.2) (-z)*charFun ξ (p.1-p.2)
  let m := freq R
  have hf (ξ : Measure ℝ) [IsProbabilityMeasure ξ] : Integrable (F ξ) (m.prod m) := by
    apply (integrable_const (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      exact (show Measurable (fun p : ℝ×ℝ => phase (p.1-p.2) (-z)) by unfold phase; fun_prop).mul
        (measurable_charFun.comp (measurable_fst.sub measurable_snd))
    · exact ae_of_all _ fun p => by simpa [F,norm_mul,phase_norm] using norm_charFun_le_one (μ := ξ) (p.1-p.2)
  let g := fun t => ‖charFun μ t-charFun ν t‖
  have hg : Measurable g := (measurable_charFun.sub measurable_charFun).norm
  have hi : Integrable (fun p : ℝ×ℝ => g (p.1-p.2)) (m.prod m) := by
    apply (integrable_const (2:ℝ)).mono' (hg.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact ae_of_all _ fun p => by simpa [g] using diff_bound μ ν (p.1-p.2)
  have hband : IntegrableOn g (Icc (-R) R) := by
    apply ((integrableOn_const (μ := volume) (C := (2:ℝ)) (s := Icc (-R) R)).2
      (Or.inr measure_Icc_lt_top)).mono' hg.aestronglyMeasurable
    exact ae_of_all _ fun t => by simpa [g] using diff_bound μ ν t
  have hm : (∫ p : ℝ×ℝ, g (p.1-p.2) ∂m.prod m) ≤ R * ∫ t in Icc (-R) R, g t := by
    rw [integral_prod_symm _ hi]
    have inner (s : ℝ) (hs : s ∈ Ioc 0 R) : (∫ t, g (t-s) ∂m) ≤ ∫ t in Icc (-R) R, g t := by
      change (∫ t in Ioc 0 R, g (t-s)) ≤ _
      rw [←intervalIntegral.integral_of_le hR,intervalIntegral.integral_comp_sub_right,
        intervalIntegral.integral_of_le (sub_le_sub_right hR s)]
      apply setIntegral_mono_set hband (ae_of_all _ fun t => norm_nonneg _) (Filter.Eventually.of_forall ?_)
      intro t ht
      exact ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
    have h := integral_mono_ae hi.integral_prod_right (integrable_const (∫ t in Icc (-R) R, g t))
      ((ae_restrict_mem measurableSet_Ioc).mono inner)
    simpa [m,freq,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hR,smul_eq_mul] using h
  have ed : ((∫ x, fejer R (x-z) ∂μ : ℝ):ℂ)-((∫ x, fejer R (x-z) ∂ν : ℝ):ℂ) =
      ∫ p, (F μ p - F ν p) ∂m.prod m := by
    rw [fejer_identity,fejer_identity,integral_sub (hf μ) (hf ν)]
  have en : ∀ p : ℝ×ℝ, ‖F μ p - F ν p‖ = g (p.1-p.2) := by
    intro p; simp [F,g,← mul_sub,norm_mul,phase_norm]
  have H := norm_integral_le_integral_norm (μ := m.prod m) (fun p => F μ p-F ν p)
  simp_rw [en] at H
  rw [← ed,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  exact H.trans hm

theorem fejer_even (R x : ℝ) : fejer R (-x) = fejer R x := by
  have he : amplitude R (-x) = starRingEnd ℂ (amplitude R x) := by
    rw [amplitude, amplitude, ← integral_conj]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    simp [phase,← Complex.exp_conj]
  simp [fejer,he]

theorem fejer_dilation {R : ℝ} (hR : 0 < R) (x : ℝ) :
    fejer R x = R^2*fejer 1 (R*x) := by
  have he : R • amplitude 1 (R*x) = amplitude R x := by
    change (R • ∫ t in Ioc 0 1, phase t (R*x)) = ∫ t in Ioc 0 R, phase t x
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le hR.le]
    have h := intervalIntegral.smul_integral_comp_mul_right (fun t => phase t x) (a := 0) (b := 1) R
    simpa only [zero_mul,one_mul,phase,mul_assoc] using h
  rw [fejer,← he,norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow,fejer]

private theorem interval_swap (μ κ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (p q : ℝ) :
    (∫ s, μ.real (Icc (p-s) (q-s)) ∂κ) = ∫ x, κ.real (Icc (p-x) (q-x)) ∂μ := by
  let H := fun s x : ℝ => (Icc p q).indicator (fun _ => (1:ℝ)) (s+x)
  have Hsec (ξ : Measure ℝ) (s : ℝ) : (∫ x, H s x ∂ξ) = ξ.real (Icc (p-s) (q-s)) := by
    rw [← integral_indicator_one (μ := ξ) (measurableSet_Icc (a := p-s) (b := q-s))]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    have hx : s+x ∈ Icc p q ↔ x ∈ Icc (p-s) (q-s) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [H,Set.indicator_apply,hx,Pi.one_apply]
  have hH : Integrable (Function.uncurry H) (κ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((measurable_const.indicator measurableSet_Icc).comp
        (measurable_fst.add measurable_snd)).aestronglyMeasurable
    · apply ae_of_all
      intro w
      dsimp [Function.uncurry,H]
      by_cases h : w.1+w.2 ∈ Icc p q <;> simp [h]
  have Hflip (x s : ℝ) : H s x = H x s := by dsimp [H]; rw [add_comm]
  simp_rw [← Hsec]
  rw [integral_integral_swap hH]
  exact integral_congr_ae (ae_of_all _ (fun x => integral_congr_ae (ae_of_all _ (Hflip x))))

/-- Integrated form of the convolution-density identity. The only input
about the smoothing law is its own interval density formula. -/
theorem interval_density (μ κ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    {R M : ℝ} (hR : 0 < R)
    (hκ : ∀ a b : ℝ, a ≤ b → κ.real (Icc a b) = (∫ t in a..b, fejer R t)/(R*M))
    {p q : ℝ} (hpq : p ≤ q) :
    (∫ s, μ.real (Icc (p-s) (q-s)) ∂κ) =
      (∫ z in p..q, ∫ x, fejer R (x-z) ∂μ)/(R*M) := by
  rw [interval_swap]
  have hinner (x : ℝ) : κ.real (Icc (p-x) (q-x)) =
      (∫ z in p..q, fejer R (x-z))/(R*M) := by
    rw [hκ _ _ (sub_le_sub_right hpq x),← intervalIntegral.integral_comp_sub_right]
    congr 1
    apply intervalIntegral.integral_congr
    intro z _
    change fejer R (z-x) = fejer R (x-z)
    rw [← fejer_even R (z-x),neg_sub]
  simp_rw [hinner, intervalIntegral.integral_of_le hpq]
  rw [integral_div]
  congr 1
  let ξ := volume.restrict (Ioc p q)
  haveI : IsFiniteMeasure ξ := ⟨by simp [ξ,Measure.restrict_apply_univ,Real.volume_Ioc]⟩
  let F := fun x z : ℝ => fejer R (x-z)
  have h1 : Measurable (fun x => fejer R x) := by
    simpa [fejer] using ((amp_meas R 0).norm.pow_const 2)
  have hi : Integrable (Function.uncurry F) (μ.prod ξ) := by
    apply (integrable_const (R^2)).mono'
    · exact (h1.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    · exact ae_of_all _ fun w => by
        simpa [F,fejer,Function.uncurry, Real.norm_eq_abs] using
          (pow_le_pow_left₀ (norm_nonneg _) (amp_bound hR.le (w.1-w.2)) 2)
  exact integral_integral_swap hi

open FejerSmoothing

private theorem baseLaw_Icc {a b : ℝ} (hab : a ≤ b) :
    baseLaw.real (Icc a b) = (∫ x in a..b, fejer 1 x)/baseMass := by
  have hnn (x : ℝ) : 0 ≤ fejer 1 x/baseMass := div_nonneg (sq_nonneg _) baseMass_pos.le
  rw [measureReal_def,baseLaw,withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal ((fejer_one_integrable.div_const baseMass).integrableOn)
      (ae_of_all _ hnn),ENNReal.toReal_ofReal (integral_nonneg hnn),
    integral_div, integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]

/-- Density formula on every interval for the actual scaled probability
measure used to remove smoothing. -/
theorem smoothingLaw_Icc (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (smoothingLaw k).real (Icc a b) =
      (∫ t in a..b, fejer ((k+1:ℕ):ℝ) t)/(((k+1:ℕ):ℝ)*baseMass) := by
  let R : ℝ := (k+1 : ℕ)
  have hR : 0 < R := by dsimp [R]; positivity
  have pre : (fun x : ℝ => x/R) ⁻¹' Icc a b = Icc (a*R) (b*R) := by
    ext x
    exact and_congr (le_div_iff₀ hR) (div_le_iff₀ hR)
  change ((baseLaw.map (fun x : ℝ => x/R)) (Icc a b)).toReal = (∫ t in a..b, fejer R t)/(R*baseMass)
  rw [Measure.map_apply (show Measurable (fun x : ℝ => x/R) by fun_prop) measurableSet_Icc,pre]
  change baseLaw.real (Icc (a*R) (b*R)) = _
  rw [baseLaw_Icc (mul_le_mul_of_nonneg_right hab hR.le),
    ← intervalIntegral.smul_integral_comp_mul_right (fun x => fejer 1 x) R]
  simp_rw [fejer_dilation hR,intervalIntegral.integral_const_mul]
  rw [smul_eq_mul,show (fun x : ℝ => fejer 1 (R*x)) = (fun x => fejer 1 (x*R)) by
    funext x; rw [mul_comm R]]
  field_simp [hR.ne',baseMass_pos.ne']
  ring

theorem smoothedMass_density (k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    smoothedMass k μ a b z =
      (∫ t in z+a..z+b, ∫ x, fejer ((k+1:ℕ):ℝ) (x-t) ∂μ)/(((k+1:ℕ):ℝ)*baseMass) := by
  unfold smoothedMass intervalMass
  simp_rw [show ∀ s : ℝ, z-s+a = z+a-s by intro; ring,
    show ∀ s : ℝ, z-s+b = z+b-s by intro; ring]
  exact interval_density μ (smoothingLaw k) (by positivity) (fun _ _ hab => smoothingLaw_Icc k hab)
    (add_le_add_left hab z)

/-- Finite-band characteristic-function comparison for actual smoothed
interval probabilities, with the factor R cancelled by kernel normalization. -/
theorem smoothedMass_difference (k : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    |smoothedMass k μ a b z-smoothedMass k ν a b z| ≤
      (b-a)/baseMass * ∫ t in Icc (-((k+1:ℕ):ℝ)) ((k+1:ℕ):ℝ), ‖charFun μ t-charFun ν t‖ := by
  let R : ℝ := (k+1 : ℕ)
  have hR : 0 < R := by dsimp [R]; positivity
  let p := z+a
  let q := z+b
  have hpq : p ≤ q := add_le_add_left hab z
  let m := volume.restrict (Ioc p q)
  haveI : IsFiniteMeasure m := ⟨by simp [m,Measure.restrict_apply_univ,Real.volume_Ioc]⟩
  let G := fun (ξ : Measure ℝ) t => ∫ x, fejer R (x-t) ∂ξ
  have hi (ξ : Measure ℝ) [IsProbabilityMeasure ξ] : Integrable (G ξ) m := by
    have hh : Measurable (fun x => fejer R x) := by simpa [fejer] using (amp_meas R 0).norm.pow_const 2
    have hm := (hh.comp (show Measurable (fun w : ℝ×ℝ => w.2-w.1) by fun_prop)).stronglyMeasurable
    apply (integrable_const (R^2)).mono' (hm.integral_prod_right' (ν := ξ)).aestronglyMeasurable
    apply ae_of_all
    intro t
    apply (norm_integral_le_integral_norm _).trans
    have hb : ∀ x, ‖fejer R (x-t)‖ ≤ R^2 := fun x => by
      simpa [fejer,Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (amp_bound hR.le (x-t)) 2
    simpa using integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const (R^2))
      (ae_of_all ξ hb)
  rw [smoothedMass_density k μ hab,smoothedMass_density k ν hab,
    intervalIntegral.integral_of_le hpq,intervalIntegral.integral_of_le hpq,← sub_div,abs_div]
  let D := ∫ t in Icc (-R) R, ‖charFun μ t-charFun ν t‖
  change |(∫ t, G μ t ∂m)-(∫ t, G ν t ∂m)| / |R*baseMass| ≤ (b-a)/baseMass*D
  rw [abs_of_pos (mul_pos hR baseMass_pos),← integral_sub (hi μ) (hi ν)]
  apply (div_le_iff₀ (mul_pos hR baseMass_pos)).mpr
  have hl := (norm_integral_le_integral_norm (μ := m) (fun t => G μ t-G ν t)).trans
    (integral_mono ((hi μ).sub (hi ν)).norm (integrable_const (R*D))
      (fun t => fejer_mean_difference μ ν hR.le t))
  rw [integral_const,smul_eq_mul] at hl
  have mm : m.real univ = b-a := by
    simp [m,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hpq,p,q]
  rw [mm,Real.norm_eq_abs] at hl
  apply hl.trans_eq
  field_simp [baseMass_pos.ne']
  ring

end GameUniqueness.FejerComparison
