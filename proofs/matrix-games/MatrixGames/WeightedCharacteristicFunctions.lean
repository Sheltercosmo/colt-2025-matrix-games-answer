import MatrixGames.HalfNormalCosineTransform
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Quadratic characteristic-function expansion and infinitesimal
projections of a symmetric square-integrable cell law. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology ComplexConjugate
namespace GameUniqueness.WeightedChar

private noncomputable def sinc₀ := dslope Real.sin 0

@[fun_prop] private theorem sinc_cont : Continuous sinc₀ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | h
  · exact continuousAt_dslope_same.2 (differentiable_sin 0)
  · exact (continuousAt_dslope_of_ne h).2 continuous_sin.continuousAt

private theorem sinc_abs (x : ℝ) : |sinc₀ x| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [sinc₀,Real.deriv_sin]
  · simp only [sinc₀,dslope_of_ne _ hx,slope_def_field,sub_zero,sin_zero,abs_div]
    exact (div_le_one (abs_pos.mpr hx)).2 abs_sin_le_abs

private theorem sinc_mul (x : ℝ) : x*sinc₀ x = sin x := by
  simpa [sinc₀,smul_eq_mul] using sub_smul_dslope Real.sin 0 x

private theorem cos_id (t x : ℝ) : cos (t*x) = 1-(t^2/2) * (x^2*(sinc₀ (t*x/2))^2) := by
  have h : cos (t*x) = (cos (t*x/2))^2 - (sin (t*x/2))^2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul' (t*x/2)
  have g := sin_sq_add_cos_sq (t*x/2)
  rw [←sinc_mul (t*x/2)] at h g
  nlinarith only [h,g]

noncomputable def quadraticFactor (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, x^2*(sinc₀ (t*x/2))^2 ∂μ

private theorem bound_integrand (t x : ℝ) : ‖x^2*(sinc₀ (t*x/2))^2‖ ≤ x^2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact (sq_le_one_iff_abs_le_one _).2 (sinc_abs _)

theorem quadraticFactor_zero (μ : Measure ℝ) : quadraticFactor μ 0 = ∫ x : ℝ, x^2 ∂μ := by
  simp [quadraticFactor,sinc₀,Real.deriv_sin]

theorem quadraticFactor_tendsto (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    Tendsto (quadraticFactor μ) (𝓝 0) (𝓝 (∫ x : ℝ, x^2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => x^2) ?_ ?_ h₂ ?_
  · apply Eventually.of_forall
    intro t
    apply Continuous.aestronglyMeasurable
    fun_prop (disch := exact sinc_cont)
  · exact Eventually.of_forall (fun t => ae_of_all _ (bound_integrand t))
  · apply ae_of_all
    intro x
    have h : Continuous (fun t : ℝ => x^2*(sinc₀ (t*x/2))^2) := by fun_prop (disch := exact sinc_cont)
    simpa [sinc₀,Real.deriv_sin] using h.continuousAt.tendsto (x := 0)

theorem cosine_expansion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (t : ℝ) :
    (∫ x, cos (t*x) ∂μ) = 1 - (t^2/2)*quadraticFactor μ t := by
  have hm : Continuous (fun x : ℝ => x^2*(sinc₀ (t*x/2))^2) := by fun_prop (disch := exact sinc_cont)
  have hi := h₂.mono' hm.aestronglyMeasurable (ae_of_all μ (bound_integrand t))
  simp_rw [cos_id]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,measureReal_univ_eq_one,
    one_smul,integral_const_mul]
  rfl

theorem charFun_eq_cos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (t : ℝ) :
    charFun μ t = ((∫ x, cos (t*x) ∂μ : ℝ):ℂ) := by
  have eq : charFun μ t = charFun μ (-t) := by
    simpa [sym.map_eq] using (charFun_map_mul (μ := μ) (-1) t)
  have re := Complex.conj_eq_iff_re.mp ((charFun_neg (μ := μ) t).symm.trans eq.symm)
  rw [←re]
  congr 1
  rw [charFun_apply_real]
  simp_rw [←Complex.ofReal_mul]
  let f := fun x : ℝ => Complex.exp (((t*x:ℝ):ℂ)*Complex.I)
  have hm : Continuous f := by dsimp [f]; fun_prop
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I (t*x)).le)
  simpa only [f,RCLike.re_eq_complex_re,Complex.exp_ofReal_mul_I_re] using (integral_re hi).symm

private noncomputable def gaussianFactor (V t : ℝ) := V * dslope Real.exp 0 (-(t^2/2)*V)

private theorem gaussian_expansion (V t : ℝ) :
    Real.exp (-(t^2/2)*V) = 1-(t^2/2)*gaussianFactor V t := by
  have h := sub_smul_dslope Real.exp 0 (-(t^2/2)*V)
  simp only [sub_zero,exp_zero,smul_eq_mul] at h
  dsimp only [gaussianFactor]
  linarith only [h]

private theorem gaussianFactor_tendsto (V : ℝ) : Tendsto (gaussianFactor V) (𝓝 0) (𝓝 V) := by
  have h : Tendsto (fun t : ℝ => -(t^2/2)*V) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => -(t^2/2)*V) by fun_prop).continuousAt.tendsto (x := 0)
  have h' := (continuousAt_dslope_same.2 (differentiable_exp 0)).tendsto.comp h
  change Tendsto (fun t : ℝ => V * dslope Real.exp 0 (-(t^2/2)*V)) _ _
  simpa [Function.comp_def] using h'.const_mul V

private theorem prod_dist {I : Type*} (a b : I → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) (s : Finset I) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i-b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h,Finset.sum_insert h]
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    have hA : ‖A‖ ≤ 1 := by
      simp only [A,norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => ha j)
    change ‖a i*A-b i*B‖ ≤ _
    rw [show a i*A-b i*B = (a i-b i)*A + b i*(A-B) by ring]
    apply (norm_add_le ..).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hA)
      ((mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ih)

private theorem gaussian_product {I : Type*} [Fintype I] (v : I → ℝ)
    (h : ∑ i, (v i)^2 = 1) (u V : ℝ) :
    (∏ i, (↑(Real.exp (-((u*v i)^2/2)*V)) : ℂ)) = (Real.exp (-(u^2/2)*V) : ℂ) := by
  rw [←Complex.ofReal_prod,←Real.exp_sum]
  congr 2
  calc
    _ = ∑ i, (-(u^2/2)*V) * (v i)^2 := Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [←Finset.mul_sum,h,mul_one]

theorem weighted_charFun_product {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (v : (n : ℕ) → I n → ℝ)
    (hu : ∀ n, ∑ j, (v n j)^2 = 1) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hv : ∀ n j, |v n j| ≤ d n) (u : ℝ) :
    Tendsto (fun n => ∏ j, charFun μ (u*v n j)) atTop
      (𝓝 ((Real.exp (-(u^2/2)*(∫ x : ℝ, x^2 ∂μ)) : ℝ):ℂ)) := by
  classical
  let V := ∫ x : ℝ, x^2 ∂μ
  have hV : 0 ≤ V := integral_nonneg (fun x => sq_nonneg _)
  let q := fun t => |quadraticFactor μ t-gaussianFactor V t|
  have hq : Tendsto q (𝓝 0) (𝓝 0) := by
    simpa [q,V] using ((quadraticFactor_tendsto μ h₂).sub (gaussianFactor_tendsto V)).abs
  have cell (t : ℝ) : ‖charFun μ t - (Real.exp (-(t^2/2)*V) : ℂ)‖ = (t^2/2)*q t := by
    rw [charFun_eq_cos μ sym,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      cosine_expansion μ h₂,gaussian_expansion]
    rw [show 1-t^2/2*quadraticFactor μ t-(1-t^2/2*gaussianFactor V t) =
        -(t^2/2)*(quadraticFactor μ t-gaussianFactor V t) by ring,abs_mul,abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ t^2/2)]
  have hgauss (t : ℝ) : ‖(Real.exp (-(t^2/2)*V) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hV
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let a := ε/(u^2+1)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨δ,hδ,hsmall⟩ := Metric.tendsto_nhds_nhds.mp hq a ha
  have hdu : Tendsto (fun n => |u| * d n) atTop (𝓝 0) := by simpa using hd.const_mul |u|
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hdu.eventually_lt_const hδ)
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_eq_norm,←gaussian_product (v n) (hu n) u V]
  apply (prod_dist _ _ (fun j => norm_charFun_le_one _) (fun j => hgauss _) _).trans_lt
  simp_rw [cell]
  calc
    _ ≤ ∑ j, ((u*v n j)^2/2)*a := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have small : |u*v n j| < δ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hv n j) (abs_nonneg _)).trans_lt (hN n hn)
      have H := hsmall (show dist (u*v n j) 0 < δ by simpa [Real.dist_eq,abs_mul] using small)
      exact (le_abs_self _).trans (by simpa [Real.dist_eq] using H.le)
    _ = (u^2/2)*a := by
      calc _ = ∑ j, (u^2/2*a) * (v n j)^2 := Finset.sum_congr rfl fun j _ => by ring
           _ = _ := by rw [←Finset.mul_sum,hu n,mul_one]
    _ < ε := by
      have h : (u^2+1)*a = ε := by dsimp [a]; field_simp
      nlinarith only [h,ha,mul_nonneg (sq_nonneg u) ha.le]

noncomputable def projectionLaw {I : Type*} [Fintype I] (μ : Measure ℝ) (v : I → ℝ) :
    Measure ℝ := (Measure.pi (fun _ : I => μ)).map (fun x => ∑ i, v i*x i)

theorem projection_charFun {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : I → ℝ) (u : ℝ) :
    charFun (projectionLaw μ v) u = ∏ j, charFun μ (u*v j) := by
  letI : MeasureSpace ℝ := ⟨μ⟩
  letI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite μ)
  have hm : Measurable (fun x : I → ℝ => ∑ i, v i*x i) := by fun_prop
  let f := fun i (z : ℝ) => Complex.exp (↑(u*v i*z)*Complex.I)
  have hp (x : I → ℝ) : Complex.exp (↑u * ↑(∑ i, v i*x i) * Complex.I) = ∏ j, f j (x j) := by
    unfold f
    rw [←Complex.exp_sum]
    congr 1
    push_cast
    simp [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  have hct : Continuous (fun x : ℝ => Complex.exp (↑u * ↑x * Complex.I)) := by fun_prop
  rw [charFun_apply_real,projectionLaw,integral_map hm.aemeasurable hct.aestronglyMeasurable]
  simp_rw [hp]
  have H := integral_fintype_prod_eq_prod I f
  change (∫ x : I → ℝ, ∏ j, f j (x j) ∂Measure.pi (fun _ : I => μ)) = ∏ j, ∫ x, f j x ∂μ at H
  rw [H]
  apply Finset.prod_congr rfl
  intro j _
  simp [charFun_apply_real,f]

/-- The characteristic functions are those of actual finite-product-law
projections; no abstract convergence assumption enters this statement. -/
theorem projection_charFun_tendsto {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (v : (n : ℕ) → I n → ℝ)
    (hu : ∀ n, ∑ j, (v n j)^2 = 1) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hv : ∀ n j, |v n j| ≤ d n) (u : ℝ) :
    Tendsto (fun n => charFun (projectionLaw μ (v n)) u) atTop
      (𝓝 ((Real.exp (-(u^2/2)*(∫ x : ℝ, x^2 ∂μ)) : ℝ):ℂ)) := by
  simp_rw [projection_charFun]
  exact weighted_charFun_product μ sym h₂ v hu d hd hv u

private theorem quadratic_cos_difference (t x y : ℝ) :
    |cos (t*x)-cos (t*y)| ≤ t^2/2 * (|x-y|^2 + 2*(|x-y| * |y|)) := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_abs (x := (t*x+t*y)/2))
    (abs_nonneg (-2:ℝ))) (abs_sin_le_abs (x := (t*x-t*y)/2)) (abs_nonneg _) (by positivity)
  apply h.trans
  rw [←mul_add,←mul_sub,abs_div,abs_div,abs_mul,abs_mul]
  have hp : |x+y| ≤ |x-y|+2*|y| := by
    have h' := abs_add_le (x-y) (2*y)
    rw [show x-y+2*y=x+y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
    exact h'
  have h' := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ |x-y|)
  have h'' := mul_le_mul_of_nonneg_left h' (sq_nonneg |t|)
  norm_num [abs_neg]
  rw [←sq_abs t,←sq_abs (x-y)]
  nlinarith only [h'']

private theorem cauchy_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ w, |f w| * |g w| ∂μ) ≤ sqrt (∫ w, (f w)^2 ∂μ) * sqrt (∫ w, (g w)^2 ∂μ) := by
  have H := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,←Real.sqrt_eq_rpow] using H

private theorem integral_marginal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {μ : Measure β} {Z : α → β} (hZ : MeasurePreserving Z P μ)
    (g : β → ℝ) (hg : Measurable g) : (∫ w, g (Z w) ∂P) = ∫ y, g y ∂μ := by
  rw [←integral_map hZ.measurable.aemeasurable hg.aestronglyMeasurable,hZ.map_eq]

/-- Uniform quadratic perturbation bound under an actual coupling of
symmetric cell laws, expressed using its mean-square distortion and the
second moment of the reference law. -/
theorem coupled_charFun_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (sμ : MeasurePreserving (fun x : ℝ => -x) μ μ) (sν : MeasurePreserving (fun x : ℝ => -x) ν ν)
    (P : Measure (ℝ×ℝ)) [IsProbabilityMeasure P]
    (hx : MeasurePreserving Prod.fst P ν) (hy : MeasurePreserving Prod.snd P μ)
    (hD : MemLp (fun w : ℝ×ℝ => w.1-w.2) 2 P) (hY : MemLp (fun y : ℝ => y) 2 μ) (t : ℝ) :
    ‖charFun ν t-charFun μ t‖ ≤ t^2/2 *
      ((∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂P) + 2*sqrt (∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂P) *
        sqrt (∫ y : ℝ, y^2 ∂μ)) := by
  let g := fun y : ℝ => cos (t*y)
  have hm : Measurable g := by dsimp [g]; fun_prop
  have hi {Z : ℝ×ℝ → ℝ} (hZ : Measurable Z) : Integrable (fun w => g (Z w)) P :=
    (integrable_const (1:ℝ)).mono' (hm.comp hZ).aestronglyMeasurable
      (ae_of_all _ fun w => abs_cos_le_one _)
  have hdiff := (hi measurable_fst).sub (hi measurable_snd)
  have hS : MemLp (fun w : ℝ×ℝ => w.2) 2 P := hY.comp_measurePreserving hy
  have hmul : Integrable (fun w : ℝ×ℝ => |w.1-w.2| * |w.2|) P := hD.norm.integrable_mul hS.norm
  rw [charFun_eq_cos ν sν,charFun_eq_cos μ sμ,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |(∫ x, g x ∂ν) - (∫ y, g y ∂μ)| ≤ _
  rw [←integral_marginal hx g hm,←integral_marginal hy g hm,←integral_sub (hi measurable_fst) (hi measurable_snd),
    ←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have H := integral_mono hdiff.norm ((hD.integrable_sq.add (hmul.const_mul 2)).const_mul (t^2/2))
    (fun w => by simpa [Real.norm_eq_abs,sq_abs,g] using quadratic_cos_difference t w.1 w.2)
  apply H.trans
  simp only [Pi.add_apply,integral_const_mul,integral_add hD.integrable_sq (hmul.const_mul 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have H' := cauchy_two hD hS
  rw [show (∫ w : ℝ×ℝ, w.2^2 ∂P) = _ from integral_marginal hy (fun y : ℝ => y^2)
    (measurable_id.pow_const 2)] at H'
  linarith

/-- A triangular array of symmetric source laws may vary with the dimension
if it converges in mean square on couplings. In particular neither a third
moment nor a uniform third-moment bound is involved. -/
theorem projection_charFun_tendsto_coupled {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (sμ : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hL : MemLp (fun y : ℝ => y) 2 μ)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (sν : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n))
    (P : ℕ → Measure (ℝ×ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (hx : ∀ n, MeasurePreserving Prod.fst (P n) (ν n))
    (hy : ∀ n, MeasurePreserving Prod.snd (P n) μ)
    (hD : ∀ n, MemLp (fun w : ℝ×ℝ => w.1-w.2) 2 (P n))
    (hcost : Tendsto (fun n => ∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂P n) atTop (𝓝 0))
    (v : (n : ℕ) → I n → ℝ) (hu : ∀ n, ∑ j, (v n j)^2 = 1)
    (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0)) (hv : ∀ n j, |v n j| ≤ d n) (u : ℝ) :
    Tendsto (fun n => charFun (projectionLaw (ν n) (v n)) u) atTop
      (𝓝 ((Real.exp (-(u^2/2)*(∫ x : ℝ, x^2 ∂μ)) : ℝ):ℂ)) := by
  let D := fun n => ∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂P n
  let V := ∫ y : ℝ, y^2 ∂μ
  let E := fun n => D n+2*sqrt (D n)*sqrt V
  have hlim : Tendsto (fun n => (u^2/2)*E n) atTop (𝓝 0) := by
    simpa [E,D,V] using (hcost.add ((hcost.sqrt.const_mul 2).mul_const (sqrt V))).const_mul (u^2/2)
  have H (n) : ‖charFun (projectionLaw (ν n) (v n)) u - charFun (projectionLaw μ (v n)) u‖ ≤ (u^2/2)*E n := by
    simp only [projection_charFun]
    apply (prod_dist _ _ (fun j => norm_charFun_le_one _) (fun j => norm_charFun_le_one _) _).trans
    calc
      _ ≤ ∑ j, ((u*v n j)^2/2)*E n := Finset.sum_le_sum (fun j _ =>
        coupled_charFun_bound μ (ν n) sμ (sν n) (P n) (hx n) (hy n) (hD n) hL _)
      _ = _ := by
        calc _ = ∑ j, (u^2/2*E n)*(v n j)^2 := Finset.sum_congr rfl fun j _ => by ring
             _ = _ := by rw [←Finset.mul_sum,hu n,mul_one]
  have h0 := squeeze_zero (fun n => norm_nonneg _) H hlim
  have hdif := tendsto_zero_iff_norm_tendsto_zero.mpr h0
  have h := hdif.add (projection_charFun_tendsto μ sμ hL.integrable_sq v hu d hd hv u)
  simpa using h

end GameUniqueness.WeightedChar
