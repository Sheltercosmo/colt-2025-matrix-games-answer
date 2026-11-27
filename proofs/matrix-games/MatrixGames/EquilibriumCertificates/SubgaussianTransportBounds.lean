import MatrixGames.EquilibriumCertificates.CenteredNoiseContractions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Variance

/-! # Second moments and transport tails under a moment-generating bound

The variance proxy bounds the raw second moment by comparing the first
two even powers in the moment-generating function at both signs. This gives
an explicit transport error for centered clipping, including atomic laws.
-/

namespace MatrixGames.EquilibriumCertificates.NoiseApproximation
open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped BigOperators NNReal Topology

private theorem even_terms (x : ℝ) : 2+x^2≤exp x+exp (-x) := by
  have h := x.hasSum_cosh.summable.sum_le_tsum (range 2) (fun i _ => by
    have : 0≤x^(2*i) := by rw [pow_mul]; positivity
    positivity)
  rw [←x.cosh_eq_tsum] at h
  norm_num [sum_range_succ,Real.cosh_eq] at h
  linarith

theorem proxy_second_moment {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (sg : HasSubgaussianMGF id c μ) : (∫ x : ℝ,x^2 ∂μ)≤c := by
  have sqInt : Integrable (fun x : ℝ => x^2) μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0)
      (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 2
  have bound (t : ℝ) (ht : 0<t) : (∫ x : ℝ,x^2 ∂μ) ≤ (c:ℝ)*exp ((c:ℝ)*t^2/2) := by
    let u := (c:ℝ)*t^2/2
    have g := integral_mono ((integrable_const 2).add (sqInt.const_mul (t^2)))
      ((sg.integrable_exp_mul t).add (sg.integrable_exp_mul (-t)))
      (fun x => by simpa [mul_pow,neg_mul] using even_terms (t*x))
    change (∫ x : ℝ,2+t^2*x^2 ∂μ)≤∫ x : ℝ,exp (t*x)+exp (-t*x) ∂μ at g
    rw [integral_add (integrable_const _) (sqInt.const_mul _),integral_const_mul,integral_const] at g
    have negInt : Integrable (fun x : ℝ => exp (-t*x)) μ := sg.integrable_exp_mul (-t)
    have posInt : Integrable (fun x : ℝ => exp (t*x)) μ := sg.integrable_exp_mul t
    rw [integral_add posInt negInt] at g
    have hl : (∫ x : ℝ,exp (t*x) ∂μ)≤exp u := sg.mgf_le t
    have hr : (∫ x : ℝ,exp (-t*x) ∂μ)≤exp u := by simpa [u,mgf] using sg.mgf_le (-t)
    simp at g
    simp only [neg_mul] at hr
    have ex := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
    rw [←exp_add,neg_add_cancel,exp_zero] at ex
    apply le_of_mul_le_mul_left (a:=t^2) _ (sq_pos_of_pos ht)
    change _ ≤ t^2*((c:ℝ)*exp u)
    have huv : t^2*((c:ℝ)*exp u)=2*(u*exp u) := by dsimp [u]; ring
    rw [huv]; nlinarith only [g,hl,hr,ex]
  have lim : Tendsto (fun t : ℝ => (c:ℝ)*exp ((c:ℝ)*t^2/2)) (𝓝[>] 0) (𝓝 (c:ℝ)) := by
    have co : Continuous (fun t : ℝ => (c:ℝ)*exp ((c:ℝ)*t^2/2)) := by fun_prop
    simpa using (co.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Set.Ioi (0:ℝ)) |>.tendsto
  exact ge_of_tendsto lim (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => bound t ht)

theorem proxy_absolute_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (sg : HasSubgaussianMGF id c μ) : (∫ x : ℝ,|x| ∂μ)≤sqrt c := by
  have sqInt : Integrable (fun x : ℝ => x^2) μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0)
      (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 2
  have mem : MemLp (fun x : ℝ => |x|) 2 μ := (memLp_two_iff_integrable_sq measurable_id.abs.aestronglyMeasurable).mpr (by simpa using sqInt)
  have h := variance_nonneg (fun x : ℝ => |x|) μ
  rw [variance_def' mem] at h
  simp only [Pi.pow_apply,sq_abs] at h
  apply (sq_le_sq₀ (integral_nonneg fun _ => abs_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_sqrt c.coe_nonneg]
  linarith only [h,proxy_second_moment sg]

private theorem clipped_displacement {r : ℝ} (hr : 0<r) (x : ℝ) : |clip r x-x|≤x^2/r := by
  unfold clip
  rw [le_div_iff₀ hr]
  rcases le_total x (-r) with lo|lo
  · rw [min_eq_right (by linarith),max_eq_left lo,abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (x+r/2)]
  rcases le_total x r with mid|hi
  · rw [min_eq_right mid,max_eq_right lo,sub_self,abs_zero,zero_mul]; positivity
  · rw [min_eq_left hi,max_eq_right (by linarith),abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg (x-r/2)]

/-- Clipping supplies a bounded, centered random variable on the original
space, preserving the proxy with explicit mean absolute transport cost. -/
theorem bounded_approximation {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (sg : HasSubgaussianMGF id c μ) (mean : ∫ x : ℝ,x ∂μ=0) {r : ℝ} (hr : 0<r) :
    let Y := fun x => clip r x-∫ z,clip r z ∂μ
    HasSubgaussianMGF Y c μ ∧ (∫ x,Y x ∂μ)=0 ∧ (∀ x,|Y x|≤2*r) ∧
      (∫ x,|Y x-x| ∂μ) ≤ 2*(c:ℝ)/r := by
  let m := ∫ z,clip r z ∂μ
  let d (x : ℝ) := clip r x-x
  have bound (x : ℝ) : |clip r x|≤r := abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have mc : Measurable (clip r) := by unfold clip; fun_prop
  have ci : Integrable (clip r) μ := (integrable_const r).mono' mc.aestronglyMeasurable (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using bound x)
  have ii : Integrable (fun x : ℝ => x) μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0) (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 1
  have si : Integrable (fun x : ℝ => x^2) μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0) (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 2
  have di : Integrable d μ := ci.sub ii
  have im : (∫ x,d x ∂μ)=m := by simp [m,d,integral_sub ci ii,mean]
  have mBound : |m|≤r := by
    exact (MeasureTheory.abs_integral_le_integral_abs (f:=clip r)).trans ((integral_mono ci.abs (integrable_const r) bound).trans_eq (by simp))
  have cc := integral_mono di.abs (si.div_const r) (clipped_displacement hr)
  rw [integral_div] at cc
  refine ⟨clipped_proxy sg mean hr.le,?_,?_,?_⟩
  · simp [integral_sub ci (integrable_const _)]
  · intro x
    exact (abs_sub _ _).trans (by linarith [bound x,mBound])
  · have cmp : (∫ x,|(clip r x-m)-x| ∂μ) ≤ ∫ x,|d x|+|m| ∂μ := by
      have hInt : Integrable (fun x => (clip r x-m)-x) μ := (ci.sub (integrable_const _)).sub ii
      apply integral_mono hInt.abs (di.abs.add (integrable_const _))
      intro x
      change |clip r x-m-x| ≤ |d x|+|m|
      rw [show clip r x-m-x=d x-m by dsimp [d]; ring]
      exact abs_sub _ _
    rw [integral_add di.abs (integrable_const _),integral_const] at cmp
    simp only [measureReal_univ_eq_one,one_smul] at cmp
    have abm := MeasureTheory.abs_integral_le_integral_abs (μ:=μ) (f:=d)
    rw [im] at abm
    change (∫ x,|(clip r x-m)-x| ∂μ) ≤ _
    have last := cc.trans (div_le_div_of_nonneg_right (proxy_second_moment sg) hr.le)
    rw [mul_div_assoc]
    linarith

end MatrixGames.EquilibriumCertificates.NoiseApproximation
