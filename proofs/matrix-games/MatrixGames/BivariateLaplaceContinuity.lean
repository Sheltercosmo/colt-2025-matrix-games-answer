import MatrixGames.CharacteristicFunctionsFromLaplace
import MatrixGames.PeriodicTestsForPlaneLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Pi.Bounds

/-! A two-dimensional Laplace continuity theorem with explicit approximation
by periodic tests. Global exponential integrability and pointwise convergence
of the transforms suffice; no external probability limit theorem is assumed. -/
namespace GameUniqueness.Curtiss
noncomputable section
open MeasureTheory Filter Complex
open scoped Topology Real BoundedContinuousFunction

private def unwrap (R : ℝ) (u : UnitAddCircle) : ℝ :=
  R*Real.arcsin ((fourier (T:=1) 1 u).im)
private theorem continuous_unwrap (R : ℝ) : Continuous (unwrap R) :=
  continuous_const.mul (Real.continuous_arcsin.comp (continuous_im.comp (fourier 1).continuous))

private theorem unwrap_wrap {R x : ℝ} (hr : 0 < R) (hx : |x| ≤ R) :
    unwrap R ((x/(2*π*R):ℝ):UnitAddCircle) = x := by
  rw [unwrap,fourier_coe_apply]
  have eqn : 2*(π:ℂ)*I*(1:ℤ)*(↑(x/(2*π*R)):ℂ)/1 = (x/R:ℝ)*I := by
    push_cast
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hR : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    ring
  simp only [Int.cast_one,ofReal_one,div_one,mul_one] at eqn ⊢
  rw [eqn,Complex.exp_im]
  simp only [mul_re,ofReal_re,I_re,mul_zero,ofReal_im,I_im,zero_mul,sub_zero,Real.exp_zero,
    mul_im,mul_one,add_zero,one_mul]
  have h : |x/R| ≤ 1 := by rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).2 hx
  have hπ := Real.pi_gt_three
  rw [Real.arcsin_sin (by linarith [(abs_le.mp h).1]) (by linarith [(abs_le.mp h).2])]
  field_simp

private def fold (R : ℝ) (z : Plane) := (unwrap R (wrap R z 0),unwrap R (wrap R z 1))
private theorem continuous_fold (R : ℝ) : Continuous (fold R) :=
  ((continuous_unwrap R).comp ((continuous_apply 0).comp (continuous_wrap R))).prodMk
    ((continuous_unwrap R).comp ((continuous_apply 1).comp (continuous_wrap R)))

private def weight (z : Plane) := Real.exp z.1+Real.exp (-z.1)+Real.exp z.2+Real.exp (-z.2)
private theorem abs_exp (x : ℝ) : |x| ≤ Real.exp x+Real.exp (-x) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; linarith [Real.add_one_le_exp x,Real.exp_pos (-x)]
  · rw [abs_of_neg (lt_of_not_ge h)]; linarith [Real.add_one_le_exp (-x),Real.exp_pos x]

private theorem fold_error (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable weight μ)
    {R : ℝ} (hr : 0 < R) (h : Plane →ᵇ ℝ) :
    dist (∫ z, h z ∂μ) (∫ z, h (fold R z) ∂μ) ≤ 2*‖h‖/R*(∫ z, weight z ∂μ) := by
  have hI : Integrable (fun z => h (fold R z)) μ := (integrable_const ‖h‖).mono'
    ((h.continuous.comp (continuous_fold R)).measurable.aestronglyMeasurable)
    (.of_forall fun z => h.norm_coe_le_norm (fold R z))
  have hBi : Integrable (fun z => h z) μ := (integrable_const ‖h‖).mono'
    h.continuous.measurable.aestronglyMeasurable (.of_forall fun z => h.norm_coe_le_norm z)
  rw [dist_eq_norm,←integral_sub hBi hI,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.const_mul _)
  filter_upwards with z
  have hw : 0 ≤ weight z := by unfold weight; positivity
  by_cases hs : |z.1| ≤ R ∧ |z.2| ≤ R
  · have he : fold R z = z := Prod.ext (unwrap_wrap hr hs.1) (unwrap_wrap hr hs.2)
    rw [he,sub_self,norm_zero]; positivity
  · have hb : R ≤ weight z := by
      dsimp [weight]
      rcases not_and_or.mp hs with hx|hy
      · linarith [abs_exp z.1,Real.exp_pos z.2,Real.exp_pos (-z.2)]
      · linarith [abs_exp z.2,Real.exp_pos z.1,Real.exp_pos (-z.1)]
    have q := mul_le_mul_of_nonneg_left hb (div_nonneg (mul_nonneg zero_le_two (norm_nonneg h)) hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at q
    exact (norm_sub_le ..).trans ((add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _)).trans
      (by simpa only [two_mul] using q))

private theorem fold_tests (P : ℕ → Measure Plane) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Plane) [IsProbabilityMeasure Q] {R : ℝ} (hr : 0 < R)
    (H : ∀ t s : ℝ, Tendsto (fun n => ∫ z, exp (I*(t*z.1+s*z.2)) ∂P n) atTop
      (𝓝 (∫ z, exp (I*(t*z.1+s*z.2)) ∂Q))) (h : Plane →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, h (fold R z) ∂P n) atTop (𝓝 (∫ z, h (fold R z) ∂Q)) := by
  let g : C(Torus,ℂ) := ⟨fun u => (h (unwrap R (u 0),unwrap R (u 1)):ℂ),
    continuous_ofReal.comp (h.continuous.comp (((continuous_unwrap R).comp (continuous_apply 0)).prodMk
      ((continuous_unwrap R).comp (continuous_apply 1))))⟩
  have E := periodic_tests P Q hr H g
  change Tendsto (fun n => ∫ z, (h (fold R z):ℂ) ∂P n) atTop (𝓝 (∫ z, (h (fold R z):ℂ) ∂Q)) at E
  simp_rw [integral_complex_ofReal] at E
  exact continuous_re.continuousAt.tendsto.comp E

/-- Curtiss continuity in two real dimensions. -/
theorem weak_of_laplace (P : ℕ → Measure Plane) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Plane) [IsProbabilityMeasure Q]
    (ip : ∀ n (t s:ℝ), Integrable (fun z => Real.exp (t*z.1+s*z.2)) (P n))
    (iq : ∀ t s:ℝ, Integrable (fun z => Real.exp (t*z.1+s*z.2)) Q)
    (L : ∀ t s:ℝ, Tendsto (fun n => ∫ z, Real.exp (t*z.1+s*z.2) ∂P n) atTop
      (𝓝 (∫ z, Real.exp (t*z.1+s*z.2) ∂Q))) (h : Plane →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, h z ∂P n) atTop (𝓝 (∫ z, h z ∂Q)) := by
  have phaseLim (t s : ℝ) : Tendsto (fun n => ∫ z, exp (I*(t*z.1+s*z.2)) ∂P n) atTop
      (𝓝 (∫ z, exp (I*(t*z.1+s*z.2)) ∂Q)) := by
    have eqn (u : ℝ) (z : Plane) : u*(t*z.1+s*z.2)=(u*t)*z.1+(u*s)*z.2 := by ring
    simp only [←ofReal_mul,←ofReal_add]
    apply phase_of_laplace P Q (fun z => t*z.1+s*z.2) (by fun_prop)
    · intro n u; simpa only [eqn] using ip n (u*t) (u*s)
    · intro u; simpa only [eqn] using iq (u*t) (u*s)
    · intro u; simpa only [eqn] using L (u*t) (u*s)
  have wform (μ : Measure Plane) (ii : ∀ t s:ℝ, Integrable (fun z => Real.exp (t*z.1+s*z.2)) μ) :
      Integrable weight μ ∧ (∫ z, weight z ∂μ) =
        (∫ z, Real.exp z.1 ∂μ)+(∫ z, Real.exp (-z.1) ∂μ)+(∫ z, Real.exp z.2 ∂μ)+(∫ z, Real.exp (-z.2) ∂μ) := by
    have A := ii 1 0
    have B := ii (-1) 0
    have C := ii 0 1
    have D := ii 0 (-1)
    simp only [one_mul,neg_one_mul,zero_mul,add_zero,zero_add] at A B C D
    refine ⟨((A.add B).add C).add D,?_⟩
    rw [←integral_add A B]
    have ab : Integrable (fun z : Plane => Real.exp z.1+Real.exp (-z.1)) μ := A.add B
    rw [←integral_add ab C]
    have abc : Integrable (fun z : Plane => Real.exp z.1+Real.exp (-z.1)+Real.exp z.2) μ := ab.add C
    rw [←integral_add abc D]; rfl
  let M := ∫ z, weight z ∂Q
  have limW : Tendsto (fun n => ∫ z, weight z ∂P n) atTop (𝓝 M) := by
    dsimp [M]
    simp_rw [(wform (P _) (ip _)).2,(wform Q iq).2]
    simpa only [one_mul,neg_one_mul,zero_mul,add_zero,zero_add] using
      (((L 1 0).add (L (-1) 0)).add (L 0 1)).add (L 0 (-1))
  have bound := limW.eventually_lt_const (show M < M+1 by linarith)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 1+6*‖h‖*(|M|+1)/ε
  have hr : 0 < R := by dsimp [R]; positivity
  have err : 2*‖h‖/R*(M+1) < ε/3 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
    have eqn : ε/3*R = ε/3 + 2*‖h‖*(|M|+1) := by
      dsimp [R]; field_simp [hε.ne']; ring
    rw [eqn]
    have H := mul_le_mul_of_nonneg_left (add_le_add_right (le_abs_self M) 1)
      (mul_nonneg zero_le_two (norm_nonneg h))
    linarith only [H,hε]
  filter_upwards [bound,Metric.tendsto_nhds.mp (fold_tests P Q hr phaseLim h) (ε/3) (by positivity)] with n hn hh
  have hl := (fold_error (P n) (wform _ (ip n)).1 hr h).trans
    (mul_le_mul_of_nonneg_left hn.le (by positivity))
  have hx := (fold_error Q (wform _ iq).1 hr h).trans
    (mul_le_mul_of_nonneg_left (show M ≤ M+1 by linarith) (by positivity))
  rw [dist_comm] at hx
  have tr := dist_triangle4 (∫ z, h z ∂P n) (∫ z, h (fold R z) ∂P n) (∫ z, h (fold R z) ∂Q) (∫ z, h z ∂Q)
  linarith

end
end GameUniqueness.Curtiss
