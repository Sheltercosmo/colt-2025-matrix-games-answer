import MatrixGames.FourierSmallBall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Probability normalization of the Fejér kernel and quantitative removal
of smoothing at either endpoint of an interval. -/
open MeasureTheory Real Set Filter
open scoped Topology
namespace GameUniqueness.FejerSmoothing
open FourierSmallBall

noncomputable def intervalMass (μ : Measure ℝ) (a b z : ℝ) := μ.real (Icc (z+a) (z+b))

private theorem mass_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    Measurable (intervalMass μ a b) := by
  let s := {w : ℝ×ℝ | w.1+a ≤ w.2 ∧ w.2 ≤ w.1+b}
  have hs : MeasurableSet s :=
    (measurableSet_le (measurable_fst.add_const a) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const b))
  exact (measurable_measure_prodMk_left (ν := μ) hs).ennreal_toReal

private theorem shift_small (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b z s δ A : ℝ)
    (hs : |s| ≤ δ) (hA : ∀ y, μ.real {x : ℝ | |x-y| ≤ δ} ≤ A) :
    |intervalMass μ a b (z-s)-intervalMass μ a b z| ≤ 2*A := by
  let L := {x : ℝ | |x-(z+a)| ≤ δ}
  let R := {x : ℝ | |x-(z+b)| ≤ δ}
  let U := Icc (z+a) (z+b)
  let V := Icc (z-s+a) (z-s+b)
  have he : μ.real (L∪R) ≤ 2*A :=
    (measureReal_union_le _ _).trans (by linarith only [hA (z+a),hA (z+b)])
  obtain ⟨hsl,hsu⟩ := abs_le.mp hs
  have hδ := (abs_nonneg s).trans hs
  have hd : U ⊆ V ∪ (L∪R) := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Or.inl hv
    · right
      change ¬(z-s+a ≤ x ∧ x ≤ z-s+b) at hv
      change z+a ≤ x ∧ x ≤ z+b at hx
      by_cases h : x < z-s+a
      · left
        change |x-(z+a)| ≤ δ
        exact abs_le.mpr ⟨by linarith [hx.1],by linarith⟩
      · have H := not_le.mp (fun h' => hv ⟨le_of_not_gt h,h'⟩)
        right
        change |x-(z+b)| ≤ δ
        exact abs_le.mpr ⟨by linarith,by linarith [hx.2]⟩
  have hd' : V ⊆ U ∪ (L∪R) := by
    intro x hx
    by_cases hv : x ∈ U
    · exact Or.inl hv
    · right
      change ¬(z+a ≤ x ∧ x ≤ z+b) at hv
      change z-s+a ≤ x ∧ x ≤ z-s+b at hx
      by_cases h : x < z+a
      · left
        change |x-(z+a)| ≤ δ
        exact abs_le.mpr ⟨by linarith [hx.1],by linarith⟩
      · have H := not_le.mp (fun h' => hv ⟨le_of_not_gt h,h'⟩)
        right
        change |x-(z+b)| ≤ δ
        exact abs_le.mpr ⟨by linarith,by linarith [hx.2]⟩
  have H := (measureReal_mono (μ := μ) hd).trans (measureReal_union_le _ _)
  have H' := (measureReal_mono (μ := μ) hd').trans (measureReal_union_le _ _)
  change |μ.real V-μ.real U| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A probability smoothing displacement has cost bounded by the mass
near both endpoints and its long-displacement probability. -/
theorem smoothing_error (μ κ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (a b z δ A C : ℝ) (hA : ∀ y, μ.real {x : ℝ | |x-y| ≤ δ} ≤ A)
    (hC : ∀ y, intervalMass μ a b y ≤ C) :
    |(∫ s, intervalMass μ a b (z-s) ∂κ) - intervalMass μ a b z| ≤
      2*A + C*κ.real {s : ℝ | δ < |s|} := by
  let m := intervalMass μ a b
  let S := {s : ℝ | δ < |s|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have h0 (x : ℝ) : 0 ≤ m x := measureReal_nonneg
  have ha : 0 ≤ A := measureReal_nonneg.trans (hA z)
  have hC' : 0 ≤ C := (h0 z).trans (hC z)
  have hi : Integrable (fun s => m (z-s)) κ :=
    (integrable_const C).mono' ((mass_meas μ a b).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs,abs_of_nonneg (h0 _)] using hC (z-s))
  have hpi : Integrable (S.indicator (fun _ : ℝ => C)) κ := (integrable_const C).indicator hS
  have H (s) : |m (z-s)-m z| ≤ 2*A+S.indicator (fun _ : ℝ => C) s := by
    by_cases hs : s ∈ S
    · rw [indicator_of_mem hs]
      apply abs_le.mpr
      constructor <;> linarith [hC (z-s),hC z,h0 z,h0 (z-s)]
    · rw [indicator_of_not_mem hs,add_zero]
      exact shift_small μ a b z s δ A (le_of_not_gt hs) hA
  have h := integral_mono (hi.sub (integrable_const (m z))).abs ((integrable_const (2*A)).add hpi) H
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_add (integrable_const _) hpi,integral_indicator_const C hS,integral_const,
    measureReal_univ_eq_one,one_smul,smul_eq_mul] at h
  change |(∫ s, m (z-s) ∂κ)-m z| ≤ _
  rw [show m z = ∫ _ : ℝ, m z ∂κ by simp,←integral_sub hi (integrable_const _),←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by simpa [Real.norm_eq_abs,S,mul_comm C] using h)

private theorem amp_one_tail (x : ℝ) (hx : x ≠ 0) : ‖amplitude 1 x‖ * |x| ≤ 2 := by
  let c : ℂ := (x:ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  have h : amplitude 1 x = (Complex.exp c-1)/c := by
    change (∫ t in Ioc (0:ℝ) 1, Complex.exp (↑(t*x)*Complex.I)) = _
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have he (t : ℝ) : ↑(t*x)*Complex.I = c*(t:ℂ) := by dsimp [c]; push_cast; ring
    simp_rw [he]
    simpa only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero]
      using integral_exp_mul_complex (a := (0:ℝ)) (b := 1) hc
  rw [h,norm_div,show ‖c‖ = |x| by simp [c,Complex.norm_real,Real.norm_eq_abs],
    div_mul_cancel₀ _ (abs_ne_zero.mpr hx)]
  exact (norm_sub_le _ _).trans_eq (by norm_num [c,Complex.norm_exp_ofReal_mul_I])

theorem fejer_one_integrable : Integrable (fejer 1) := by
  have hm : Measurable (fejer 1) := by
    simpa [fejer] using ((amp_meas 1 0).norm.pow_const 2)
  apply (integrable_inv_one_add_sq.const_mul 5).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change fejer 1 x ≤ 5*(1+x^2)⁻¹
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  have ha := amp_bound (T := 1) (by norm_num) x
  have ha' := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have htail : ‖amplitude 1 x‖*|x| ≤ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    · exact amp_one_tail x hx
  have ht := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) htail 2
  rw [mul_pow,sq_abs] at ht
  change ‖amplitude 1 x‖^2*(1+x^2) ≤ 5
  nlinarith only [ha',ht]

noncomputable def baseMass := ∫ x, fejer 1 x

theorem baseMass_pos : 0 < baseMass := by
  have hc : IntegrableOn (fun _ : ℝ => (1/4:ℝ)) (Icc (-1) 1) := integrableOn_const.2 (.inr measure_Icc_lt_top)
  have H := integral_mono (hc.integrable_indicator measurableSet_Icc) fejer_one_integrable
    (fun x => by
      by_cases hx : x ∈ Icc (-1:ℝ) 1
      · rw [indicator_of_mem hx]
        have h := kernel_window (T := 1) (x := x) (by norm_num) (by simpa using abs_le.mpr hx)
        linarith
      · rw [indicator_of_not_mem hx]
        exact sq_nonneg _)
  rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num)] at H
  dsimp [baseMass]
  linarith

noncomputable def baseLaw : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (fejer 1 x/baseMass))

instance : IsProbabilityMeasure baseLaw := by
  constructor
  rw [baseLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (fejer_one_integrable.div_const baseMass)
      (ae_of_all _ fun x => div_nonneg (sq_nonneg _) baseMass_pos.le),
    integral_div,show (∫ x, fejer 1 x) = baseMass from rfl,div_self baseMass_pos.ne',ENNReal.ofReal_one]

noncomputable def smoothingLaw (k : ℕ) : Measure ℝ :=
  baseLaw.map (fun x : ℝ => x/((k+1:ℕ):ℝ))

instance (k : ℕ) : IsProbabilityMeasure (smoothingLaw k) :=
  isProbabilityMeasure_map (measurable_id.div_const _).aemeasurable

theorem smoothing_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => (smoothingLaw k).real {s : ℝ | δ < |s|}) atTop (𝓝 0) := by
  let S := {s : ℝ | δ < |s|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  let f := fun (k : ℕ) (x : ℝ) => S.indicator (fun _ : ℝ => (1:ℝ)) (x/((k+1:ℕ):ℝ))
  have ht (k) : (smoothingLaw k).real S = ∫ x, f k x ∂baseLaw := by
    rw [←show (∫ x, S.indicator (fun _ : ℝ => (1:ℝ)) x ∂smoothingLaw k) = (smoothingLaw k).real S by
      simp only [integral_indicator_const (1:ℝ) hS,smul_eq_mul,mul_one]]
    exact integral_map (φ := fun x : ℝ => x/((k+1:ℕ):ℝ)) (μ := baseLaw)
      (f := S.indicator (fun _ : ℝ => (1:ℝ))) (measurable_id.div_const _).aemeasurable
      ((measurable_const.indicator hS).aestronglyMeasurable)
  change Tendsto (fun k => (smoothingLaw k).real S) _ _
  simp_rw [ht]
  have H := tendsto_integral_of_dominated_convergence (μ := baseLaw) (F := f) (f := fun _ : ℝ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun k => ((measurable_const.indicator hS).comp (measurable_id.div_const _)).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun x => by
      change ‖S.indicator (fun _ : ℝ => (1:ℝ)) (x/((k+1:ℕ):ℝ))‖ ≤ 1
      by_cases hx : x/((k+1:ℕ):ℝ) ∈ S
      · rw [indicator_of_mem hx]; norm_num
      · rw [indicator_of_not_mem hx]; norm_num)
    (ae_of_all _ fun x => by
      have h := (tendsto_const_div_atTop_nhds_zero_nat x).comp (tendsto_add_atTop_nat 1)
      have h' := h.abs.eventually_lt_const (by simpa using hδ : |(0:ℝ)| < δ)
      apply tendsto_const_nhds.congr'
      filter_upwards [h'] with k hk
      exact (indicator_of_not_mem (show x/((k+1:ℕ):ℝ) ∉ S from (not_lt.mpr hk.le)) _).symm)
  simpa using H

noncomputable def smoothedMass (k : ℕ) (μ : Measure ℝ) (a b z : ℝ) :=
  ∫ s, intervalMass μ a b (z-s) ∂smoothingLaw k

private theorem scaled_error (k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b z δ A C r : ℝ) (hr : 0 < r)
    (hl : ∀ y, r*μ.real {x : ℝ | |x-y| ≤ δ} ≤ A)
    (hc : ∀ y, r*intervalMass μ a b y ≤ C) :
    r*|smoothedMass k μ a b z-intervalMass μ a b z| ≤
      2*A+C*(smoothingLaw k).real {s : ℝ | δ < |s|} := by
  have H := smoothing_error μ (smoothingLaw k) a b z δ (A/r) (C/r)
    (fun y => (le_div_iff₀ hr).2 (by simpa only [mul_comm r] using hl y))
    (fun y => (le_div_iff₀ hr).2 (by simpa only [mul_comm r] using hc y))
  apply (mul_le_mul_of_nonneg_left H hr.le).trans_eq
  field_simp

/-- Removal of all shifts, uniformly over moving interval centers. A
coarse interval bound, arbitrarily small endpoint-strip bounds, and
comparison at every fixed smoothing scale suffice. -/
theorem interval_comparison (μ ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    [∀ n, IsProbabilityMeasure (ν n)] (a b : ℝ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (C : ℝ) (_hC : 0 ≤ C)
    (coarse : ∀ᶠ n in atTop, ∀ z : ℝ,
      r n*intervalMass (μ n) a b z ≤ C ∧ r n*intervalMass (ν n) a b z ≤ C)
    (fine : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : ℝ,
      r n*(μ n).real {x : ℝ | |x-z| ≤ δ} ≤ η ∧ r n*(ν n).real {x : ℝ | |x-z| ≤ δ} ≤ η)
    (smooth : ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z : ℝ,
      r n*|smoothedMass k (μ n) a b z-smoothedMass k (ν n) a b z| ≤ η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ,
      r n*|intervalMass (μ n) a b z-intervalMass (ν n) a b z| ≤ ε := by
  intro ε hε
  obtain ⟨δ,hδ,Hfine⟩ := fine (ε/8) (by positivity)
  have ht := (smoothing_tail hδ).const_mul C
  have hT : Tendsto (fun k => C*(smoothingLaw k).real {s : ℝ | δ < |s|}) atTop (𝓝 0) :=
    by simpa using ht
  obtain ⟨k,hk⟩ := (hT.eventually_lt_const (by positivity : 0 < ε/8)).exists
  filter_upwards [coarse,Hfine,smooth k (ε/4) (by positivity)] with n hn hf hs
  intro z
  have h₁ := scaled_error k (μ n) a b z δ (ε/8) C (r n) (hr n)
    (fun y => (hf y).1) (fun y => (hn y).1)
  have h₂ := scaled_error k (ν n) a b z δ (ε/8) C (r n) (hr n)
    (fun y => (hf y).2) (fun y => (hn y).2)
  have h₃ := abs_sub_le (intervalMass (μ n) a b z) (smoothedMass k (μ n) a b z) (intervalMass (ν n) a b z)
  have h₄ := abs_sub_le (smoothedMass k (μ n) a b z) (smoothedMass k (ν n) a b z) (intervalMass (ν n) a b z)
  rw [abs_sub_comm (intervalMass (μ n) a b z) (smoothedMass k (μ n) a b z)] at h₃
  have hb := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₄ _)) (hr n).le
  nlinarith only [hb,h₁,h₂,hs z,hk]

end GameUniqueness.FejerSmoothing
