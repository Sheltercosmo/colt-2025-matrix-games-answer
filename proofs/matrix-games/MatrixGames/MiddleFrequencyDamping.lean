import MatrixGames.HalfNormalCosineTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Uniform middle-frequency damping via a cosine deficit. The symmetric
cell distribution can be discrete. No lattice classification is required. -/
namespace GameUniqueness.MiddleFrequency
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

private theorem cos_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun x : ℝ => Real.cos (u*x)) μ :=
  (integrable_const (1:ℝ)).mono' ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem char_norm (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (u : ℝ) :
    ‖charFun μ u‖ = |∫ x, Real.cos (u*x) ∂μ| := by
  have eq : charFun μ u = charFun μ (-u) := by
    simpa [sym.map_eq] using (charFun_map_mul (μ := μ) (-1) u)
  have re := Complex.conj_eq_iff_re.mp ((charFun_neg (μ := μ) u).symm.trans eq.symm)
  let f := fun x : ℝ => Complex.exp (((u*x:ℝ):ℂ)*Complex.I)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (u*x)).le)
  have h : (charFun μ u).re = ∫ x, Real.cos (u*x) ∂μ := by
    rw [charFun_apply_real]; simp_rw [← Complex.ofReal_mul]
    simpa only [f,RCLike.re_eq_complex_re,Complex.exp_ofReal_mul_I_re]
      using (integral_re hi).symm
  calc
    _ = ‖((charFun μ u).re : ℂ)‖ := congrArg norm re.symm
    _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,h]

private theorem cosine_deficit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (u : ℝ) :
    (∫ x, 1-Real.cos ((2*u)*x) ∂μ) ≤ 4*(1-‖charFun μ u‖) := by
  rw [char_norm μ sym]
  have point (x : ℝ) : 1-Real.cos ((2*u)*x) ≤ 4*(1-|Real.cos (u*x)|) := by
    rw [mul_assoc,Real.cos_two_mul]
    nlinarith [sq_abs (Real.cos (u*x)),sq_nonneg (1-|Real.cos (u*x)|)]
  have h := integral_mono ((integrable_const 1).sub (cos_int μ (2*u)))
    (((integrable_const 1).sub (cos_int μ u).abs).const_mul 4) point
  change _ ≤ ∫ x, 4*(1-|Real.cos (u*x)|) ∂μ at h
  rw [integral_const_mul,integral_sub (integrable_const _) (cos_int μ u).abs,integral_const] at h
  have H := norm_integral_le_integral_norm (μ := μ) (f := fun x : ℝ => Real.cos (u*x))
  simp only [Real.norm_eq_abs] at H
  simpa using h.trans (by simpa using (show 4*(1-(∫ x, |Real.cos (u*x)| ∂μ)) ≤
    4*(1-|∫ x, Real.cos (u*x) ∂μ|) by linarith))

/-- On any cell window D where the empirical cosine deficit is at least
δ per coefficient, the actual product of cell characteristic functions is
exponentially small in the number of coefficients. -/
theorem product_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (b : Fin n → ℝ)
    (t δ : ℝ) (D : Set ℝ) (meas : MeasurableSet D)
    (gap : ∀ x ∈ D, (n:ℝ)*δ ≤ ∑ j, (1-Real.cos ((2*(t*b j))*x))) :
    ‖∏ j, charFun μ (t*b j)‖ ≤ Real.exp (-((n:ℝ)*δ*μ.real D)/4) := by
  let f := fun x : ℝ => ∑ j, (1-Real.cos ((2*(t*b j))*x))
  have hi : Integrable f μ := integrable_finset_sum _ (fun j _ =>
    (integrable_const _).sub (cos_int μ (2*(t*b j))))
  have hf (x : ℝ) : 0 ≤ f x := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (Real.cos_le_one _)
  have lo := (setIntegral_ge_of_const_le meas (measure_ne_top μ D) gap hi.integrableOn).trans
    (setIntegral_le_integral hi (.of_forall hf))
  have hi' : (∫ x, f x ∂μ) ≤ 4*∑ j, (1-‖charFun μ (t*b j)‖) := by
    dsimp only [f]
    rw [integral_finset_sum (f := fun j x => 1-Real.cos ((2*(t*b j))*x)) Finset.univ
      (fun j _ => (integrable_const _).sub (cos_int μ _)),Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cosine_deficit μ sym _
  rw [norm_prod]
  calc
    _ ≤ ∏ j, Real.exp (‖charFun μ (t*b j)‖-1) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro j _; linarith [Real.add_one_le_exp (‖charFun μ (t*b j)‖-1)]
    _ = Real.exp (-∑ j, (1-‖charFun μ (t*b j)‖)) := by
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]; simp
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [lo.trans hi'])

theorem positive_window (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : 0 < μ {x | x ≠ (0:ℝ)}) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ 0 < μ.real {x : ℝ | l ≤ |x| ∧ |x| ≤ L} := by
  let D := fun k : ℕ => {x : ℝ | ((k+1:ℕ):ℝ)⁻¹ ≤ |x| ∧ |x| ≤ (k+1:ℕ)}
  have inc : {x | x ≠ (0:ℝ)} ⊆ ⋃ k, D k := by
    intro x hx
    have hx' : 0 < |x| := abs_pos.mpr hx
    obtain ⟨k,hk⟩ := exists_nat_gt (max |x| (|x|)⁻¹)
    have H : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
    refine mem_iUnion.mpr ⟨k,?_,(le_max_left _ _).trans (hk.le.trans H)⟩
    simpa using inv_anti₀ (inv_pos.mpr hx') ((le_max_right _ _).trans (hk.le.trans H))
  obtain ⟨k,hk⟩ : ∃ k, μ (D k) ≠ 0 := by
    by_contra! H
    exact h.ne' (measure_mono_null inc (measure_iUnion_null H))
  exact ⟨_,_,by positivity,by positivity,ENNReal.toReal_pos hk (measure_ne_top μ (D k))⟩

/-- Uniform exponential damping throughout any compact band away from zero.
The one-dimensional cost is the expected absolute distance in *any* coupling
of the empirical weights to sqrt(2) times the positive part of a Gaussian.
This needs symmetry and nondegeneracy but no density or moments of μ. -/
theorem halfNormal_middle_band (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nontriv : 0 < μ {x | x ≠ (0:ℝ)})
    (t₀ T : ℝ) (ht₀ : 0 < t₀) (hT : 0 < T) :
    ∃ η > 0, ∃ c > 0, ∀ {n : ℕ}, 0 < n → ∀ (b : Fin n → ℝ)
      (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P],
      (∀ j : Fin n, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹) →
      P.map Prod.snd = ProbabilityTheory.gaussianReal 0 1 →
      (∫ w : Fin n × ℝ, |b w.1 - Real.sqrt 2*max w.2 0| ∂P) ≤ η →
      ∀ t, t₀ ≤ |t| → |t| ≤ T → ‖∏ j, charFun μ (t*b j)‖ ≤ Real.exp (-c*n) := by
  obtain ⟨l,L,hl,hL,hm⟩ := positive_window μ nontriv
  let D := {x : ℝ | l ≤ |x| ∧ |x| ≤ L}
  let d := (1-Real.exp (-(2*t₀*l)^2))/4
  have hd : 0 < d := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    have : 0 < 2*t₀*l := by positivity
    exact neg_neg_of_pos (sq_pos_of_pos this)))) (by norm_num)
  let U := 2*T*L
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨d/U,div_pos hd hU,d*μ.real D/4,div_pos (mul_pos hd hm) (by norm_num),?_⟩
  intro n hn b P _ hi hz hcost t hlow hupp
  have meas : MeasurableSet D := (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  apply (product_bound μ sym b t d D meas ?_).trans_eq
  · congr 1; ring
  intro x hx
  let u := 2*t*x
  have habs : |u| = 2 * |t| * |x| := by simp [u,abs_mul]
  have hlw : 2*t₀*l ≤ |u| := by rw [habs]; gcongr; exact hx.1
  have hup : |u| ≤ U := by dsimp only [U]; rw [habs]; gcongr; exact hx.2
  have hex : Real.exp (-(u^2)) ≤ Real.exp (-(2*t₀*l)^2) := by
    apply Real.exp_le_exp.mpr
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t₀*l) hlw 2
    rw [sq_abs] at H
    linarith
  have H := HalfNormal.empirical_cos_coupling b P hi hz u
  have H' := (le_abs_self _).trans H
  have hA := mul_le_mul_of_nonneg_left hcost (abs_nonneg u)
  have hB := mul_le_mul_of_nonneg_right hup (div_nonneg hd.le hU.le)
  have hc : U*(d/U) = d := by field_simp
  have hmean : (∑ j, Real.cos (u*b j))/(n:ℝ) ≤ 1-d := by
    dsimp only [d] at *
    linarith
  have hsum := (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mp hmean
  have he (j : Fin n) : (2*(t*b j))*x = u*b j := by dsimp [u]; ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  linarith

end GameUniqueness.MiddleFrequency
