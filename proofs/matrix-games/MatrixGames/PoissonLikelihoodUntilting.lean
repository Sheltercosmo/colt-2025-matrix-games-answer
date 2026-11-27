import MatrixGames.PoissonConditioningLikelihood
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Normalization supplies the global likelihood control needed to
de-Poissonize. The lower error is uniformly small because the limiting
Gaussian tilt vanishes at infinity. -/
namespace GameUniqueness.PoissonBridge
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction

noncomputable def ambientScore (N k : ℕ) (f : ℝ≥0) : ℝ :=
  ((k:ℝ)+(N:ℝ)*f-N)/Real.sqrt N

noncomputable def ambientWeight (N k : ℕ) (f g : ℝ≥0) : ℝ :=
  if k ≤ N then likelihood N (N-k) f g else 0

theorem ambientWeight_nonneg (N k : ℕ) (f g : ℝ≥0) : 0≤ambientWeight N k f g := by
  unfold ambientWeight likelihood
  split_ifs
  · exact div_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg) (sq_nonneg _)
  · rfl

theorem tilt_bounds (x : ℝ × ℝ) : 0≤tilt x ∧ tilt x≤2 := by
  unfold tilt
  exact ⟨by positivity, by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (sq_nonneg x.1) (sq_nonneg x.2)))]⟩

private theorem tilt_small (ε : ℝ) (he : 0<ε) : ∃ B : ℝ, 1≤B ∧ ∀ x : ℝ × ℝ,
    (B < |x.1| ∨ B < |x.2|) → tilt x ≤ ε := by
  obtain ⟨B,hB,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (half_pos he))).exists
  refine ⟨B,hB,fun x hx => ?_⟩
  have hh {y : ℝ} (hh : B < |y|) : B ≤ y^2 := by
    have h : 1 ≤ |y| := hB.trans hh.le
    nlinarith only [hh,hB,sq_abs y,mul_nonneg (abs_nonneg y) (sub_nonneg.mpr h)]
  have hxy : B ≤ x.1^2+x.2^2 := by rcases hx with hx|hx <;> linarith [hh hx,sq_nonneg x.1,sq_nonneg x.2]
  unfold tilt
  linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]

/-- Global, dimension-uniform one-sided control, including k>N and zero
pass probabilities. No tail bound for the Poissonized core is required. -/
theorem global_lower (ε : ℝ) (he : 0<ε) : ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (f g : ℝ≥0),
    min (f:ℝ) (g:ℝ) ≤ 1/2 → 1/2 ≤ max (f:ℝ) (g:ℝ) →
    tilt (ambientScore N k f, ambientScore N k g) ≤ ambientWeight N k f g + ε := by
  obtain ⟨B,hB,small⟩ := tilt_small ε he
  have large : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [likelihood_uniform B ε he,large.eventually_gt_atTop (2*B),eventually_gt_atTop 0]
    with N uniform hN hn
  intro k f g lo hi
  let X := (ambientScore N k f,ambientScore N k g)
  by_cases h : B < |X.1| ∨ B < |X.2|
  · exact (small X h).trans (le_add_of_nonneg_left (ambientWeight_nonneg ..))
  push_neg at h
  have pos : 0 < (N:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr pos
  have hs2 := Real.sq_sqrt pos.le
  have hk : k ≤ N := by
    by_contra! hkn
    have hkn' : (N:ℝ) < k := by exact_mod_cast hkn
    have bound (p : ℝ≥0) (hb : |ambientScore N k p| ≤ B) : (p:ℝ) < 1/2 := by
      have H := (div_le_iff₀ hs).mp (abs_le.mp hb).2
      by_contra! hg
      change (k:ℝ)+(N:ℝ)*p-N ≤ B*Real.sqrt N at H
      nlinarith only [H,hkn',mul_le_mul_of_nonneg_left hg pos.le,hs2,
        mul_pos (sub_pos.mpr hN) hs]
    exact (not_le_of_gt (max_lt (bound _ h.1) (bound _ h.2))) hi
  have eq (p : ℝ≥0) : ambientScore N k p = score N (N-k) p := by
    simp only [ambientScore,score,Nat.cast_sub hk]; ring
  rw [ambientWeight,if_pos hk,eq,eq]
  have hs := uniform (N-k) f g lo hi ((eq f) ▸ h.1) ((eq g) ▸ h.2)
  linarith only [(abs_lt.mp hs).1]

/-- Equal total mass upgrades a uniform one-sided approximation to full
L¹ convergence, without any moment assumption on the approximating likelihood. -/
theorem likelihood_L1 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (W H : (n : ℕ) → Ω n → ℝ) (hw : ∀ n, Integrable (W n) (P n))
    (hh : ∀ n, Integrable (H n) (P n)) (c : ℝ)
    (wmass : Tendsto (fun n => ∫ x, W n x ∂P n) atTop (𝓝 c))
    (hmass : Tendsto (fun n => ∫ x, H n x ∂P n) atTop (𝓝 c))
    (lower : ∀ ε>0, ∀ᶠ n in atTop, ∀ᵐ x ∂P n, H n x ≤ W n x + ε) :
    Tendsto (fun n => ∫ x, |W n x-H n x| ∂P n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have D := wmass.sub hmass
  rw [sub_self] at D
  filter_upwards [lower (ε/4) (by positivity),D.eventually_lt_const (show 0<ε/4 by positivity)] with n hn hD
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have B : (∫ x, |W n x-H n x| ∂P n) ≤ ∫ x, (W n x-H n x)+2*(ε/4) ∂P n := by
    apply integral_mono_ae ((hw n).sub (hh n)).abs (((hw n).sub (hh n)).add (integrable_const _))
    filter_upwards [hn] with x hx
    change |W n x-H n x| ≤ W n x-H n x+2*(ε/4)
    rw [abs_le]
    constructor <;> linarith
  have hI : Integrable (fun x => W n x-H n x) (P n) := (hw n).sub (hh n)
  rw [integral_add hI (integrable_const _),integral_sub (hw n) (hh n)] at B
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at B
  change (∫ x, W n x ∂P n) - (∫ x, H n x ∂P n) < ε/4 at hD
  linarith

noncomputable def gaussianPair (v : ℝ≥0) : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 v)
instance (v : ℝ≥0) : IsProbabilityMeasure (gaussianPair v) := by unfold gaussianPair; infer_instance

theorem gaussian_pair_laplace (v : ℝ≥0) (t s : ℝ) :
    (∫ z, Real.exp (t*z.1+s*z.2) ∂gaussianPair v) = Real.exp ((v:ℝ)*(t^2+s^2)/2) := by
  have H (a : ℝ) : (∫ x : ℝ, Real.exp (a*x) ∂gaussianReal 0 v) = Real.exp ((v:ℝ)*a^2/2) := by
    have G := mgf_gaussianReal (X := id) (p := gaussianReal 0 v) (μ := 0) (v := v) (by rw [Measure.map_id]) a
    simpa only [mgf,id_eq,zero_mul,zero_add] using G
  unfold gaussianPair
  simp_rw [Real.exp_add (t*_) (s*_)]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (t*x)) (fun y : ℝ => Real.exp (s*y)),H,H,←Real.exp_add]
  congr 1; ring

theorem gaussian_pair_laplace_integrable (v : ℝ≥0) (t s : ℝ) :
    Integrable (fun z : ℝ × ℝ => Real.exp (t*z.1+s*z.2)) (gaussianPair v) := by
  by_contra h
  exact Real.exp_ne_zero _ ((gaussian_pair_laplace v t s).symm.trans (integral_undef h))

private theorem gaussian_density_tilt (x : ℝ) :
    gaussianPDFReal 0 (1/2) x * (Real.sqrt 2*Real.exp (-(x^2))) = gaussianPDFReal 0 (1/4) x := by
  unfold gaussianPDFReal
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero]
  rw [show 2*Real.pi*(1/2) = Real.pi by ring,show 2*Real.pi*(1/4) = Real.pi/2 by ring,
    Real.sqrt_div Real.pi_pos.le]
  have hs := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_one,show -(x^2)/(1/2)= -(x^2)+ -(x^2) by ring,Real.exp_add]
  field_simp; ring

/-- The two-dimensional normalized Gaussian tilt has variance one quarter
in each coordinate and retains independence. -/
theorem gaussian_tilt : (gaussianPair (1/2)).withDensity (fun z => ENNReal.ofReal (tilt z)) =
    gaussianPair (1/4) := by
  let h := fun (x : ℝ) => ENNReal.ofReal (Real.sqrt 2*Real.exp (-(x^2)))
  have hm : Measurable h := by dsimp [h]; fun_prop
  have univ : (gaussianReal 0 (1/2)).withDensity h = gaussianReal 0 (1/4) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1/2:ℝ≥0)≠0),
        gaussianReal_of_var_ne_zero 0 (by norm_num : (1/4:ℝ≥0)≠0),
        ←withDensity_mul _ (measurable_gaussianPDF ..) hm]
    congr 1
    funext x
    change ENNReal.ofReal (gaussianPDFReal 0 (1/2) x) * ENNReal.ofReal _ = ENNReal.ofReal _
    rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..),gaussian_density_tilt]
  have pair (z : ℝ × ℝ) : ENNReal.ofReal (tilt z) = h z.1 * h z.2 := by
    dsimp only [h,tilt]
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [neg_add,Real.exp_add,mul_mul_mul_comm _ _ (Real.sqrt 2),Real.mul_self_sqrt (by norm_num)]
  unfold gaussianPair
  simp_rw [pair]
  rw [←prod_withDensity hm hm,univ]

private noncomputable def tiltTest : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨tilt,by unfold tilt; fun_prop⟩ 2 (fun x y => by
    change |tilt x-tilt y|≤2
    have hx := tilt_bounds x
    have hy := tilt_bounds y
    rw [abs_le]
    constructor <;> linarith)

theorem gaussian_tilt_test (h : ℝ × ℝ → ℝ) :
    (∫ x, tilt x*h x ∂gaussianPair (1/2)) = ∫ x, h x ∂gaussianPair (1/4) := by
  rw [←gaussian_tilt,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => ENNReal.ofReal (tilt x)) by unfold tilt; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (tilt_bounds _).1,smul_eq_mul]

/-- Fixed-dimensional joint weak convergence from the Poissonized core
CLT and normalization of the actual likelihood. The conclusion uses all
bounded continuous tests, with a genuine product Gaussian reference law. -/
theorem fixed_tests_of_mixed {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (k : (n : ℕ) → Ω n → ℕ) (f g : (n : ℕ) → Ω n → ℝ≥0)
    (X : (n : ℕ) → Ω n → ℝ × ℝ) (W : (n : ℕ) → Ω n → ℝ)
    (scores : ∀ n x, X n x = (ambientScore (N n) (k n x) (f n x),ambientScore (N n) (k n x) (g n x)))
    (weight : ∀ n x, W n x = ambientWeight (N n) (k n x) (f n x) (g n x))
    (bracket : ∀ n, ∀ᵐ x ∂P n,
      min (f n x:ℝ) (g n x:ℝ) ≤ 1/2 ∧ 1/2 ≤ max (f n x:ℝ) (g n x:ℝ))
    (hm : ∀ n, Measurable (X n)) (hw : ∀ n, Integrable (W n) (P n))
    (mass : Tendsto (fun n => ∫ x, W n x ∂P n) atTop (𝓝 1))
    (mixed : ∀ h : (ℝ × ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ x, h (X n x) ∂P n) atTop
      (𝓝 (∫ z, h z ∂gaussianPair (1/2)))) (h : (ℝ × ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h (X n x)*W n x ∂P n) atTop (𝓝 (∫ z, h z ∂gaussianPair (1/4))) := by
  let H := fun n x => tilt (X n x)
  have hi (n) : Integrable (H n) (P n) := (integrable_const (2:ℝ)).mono'
    (tiltTest.continuous.measurable.comp (hm n)).aestronglyMeasurable (.of_forall fun x => by
      change ‖tilt (X n x)‖≤2; rw [Real.norm_eq_abs,abs_of_nonneg (tilt_bounds _).1]; exact (tilt_bounds _).2)
  have hmass := mixed tiltTest
  change Tendsto _ _ (𝓝 (∫ z, tilt z ∂gaussianPair (1/2))) at hmass
  have one := gaussian_tilt_test (fun _ => 1)
  simp only [mul_one,integral_const,measureReal_univ_eq_one,one_smul] at one
  rw [one] at hmass
  have L := likelihood_L1 P W H hw hi 1 mass hmass (by
    intro ε he
    filter_upwards [hN.eventually (global_lower ε he)] with n hn
    filter_upwards [bracket n] with x hx
    dsimp only [H]; rw [scores,weight]; exact hn _ _ _ hx.1 hx.2)
  have hh := mixed (h*tiltTest)
  change Tendsto (fun n => ∫ x, h (X n x)*H n x ∂P n) _
    (𝓝 (∫ z, h z*tilt z ∂gaussianPair (1/2))) at hh
  simp_rw [mul_comm (h _) (tilt _),gaussian_tilt_test] at hh
  have D : Tendsto (fun n => ∫ x, h (X n x)*(W n x-H n x) ∂P n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => ‖h‖*(∫ x, |W n x-H n x| ∂P n)) atTop (𝓝 0)
      from by simpa using L.const_mul ‖h‖)
    apply Eventually.of_forall
    intro n
    apply (norm_integral_le_integral_norm _).trans
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (((hw n).sub (hi n)).abs.const_mul ‖h‖)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (norm_nonneg _)
  have C := hh.add D
  rw [add_zero] at C
  apply C.congr' (Eventually.of_forall fun n => ?_)
  have hm' := (h.continuous.measurable.comp (hm n)).aestronglyMeasurable (μ := P n)
  have hb : ∃ C, ∀ x, ‖h (X n x)‖ ≤ C := ⟨‖h‖,fun x => h.norm_coe_le_norm _⟩
  change (∫ x, h (X n x)*H n x ∂P n) + (∫ x, h (X n x)*(W n x-H n x) ∂P n) = _
  have i1 : Integrable (fun x => h (X n x)*H n x) (P n) := (hi n).bdd_mul hm' hb
  have i2 : Integrable (fun x => h (X n x)*(W n x-H n x)) (P n) := ((hw n).sub (hi n)).bdd_mul hm' hb
  rw [←integral_add i1 i2]
  apply integral_congr_ae (.of_forall fun x => ?_)
  dsimp; ring

end GameUniqueness.PoissonBridge
