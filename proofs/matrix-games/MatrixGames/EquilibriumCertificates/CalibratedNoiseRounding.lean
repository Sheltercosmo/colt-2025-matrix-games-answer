import MatrixGames.EquilibriumCertificates.SubgaussianTransportBounds
import MatrixGames.EquilibriumCertificates.WeightedBlockContrast
import MatrixGames.BoundedDifferences
import Mathlib.MeasureTheory.Function.Floor

/-! # Rounding a bounded centered payoff law

The perturbation from rounding and recentering need not be independent of
the original payoff. A convex mixture of two random variables with the
same sub-Gaussian proxy retains that proxy, even under arbitrary dependence.
This yields a calibrated finite grid for any bounded centered input.
-/

namespace GameUniqueness.EquilibriumCertificates.NoiseGrid
open MeasureTheory ProbabilityTheory Real Filter Set BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem convex_proxy {X Y : Ω→ℝ} {c : ℝ≥0} {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (sum : a+b=1)
    (mx : Measurable X) (my : Measurable Y) (sx : HasSubgaussianMGF X c μ) (sy : HasSubgaussianMGF Y c μ) :
    HasSubgaussianMGF (fun w => a*X w+b*Y w) c μ := by
  have point (t : ℝ) (w : Ω) : exp (t*(a*X w+b*Y w))≤a*exp (t*X w)+b*exp (t*Y w) := by
    have h := convexOn_exp.2 (mem_univ (t*X w)) (mem_univ (t*Y w)) ha hb sum
    simpa only [smul_eq_mul,show a*(t*X w)+b*(t*Y w)=t*(a*X w+b*Y w) by ring] using h
  have int (t : ℝ) : Integrable (fun w => exp (t*(a*X w+b*Y w))) μ := by
    apply (((sx.integrable_exp_mul t).const_mul a).add ((sy.integrable_exp_mul t).const_mul b)).mono'
      (show Measurable (fun w => exp (t*(a*X w+b*Y w))) by fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using point t w
  refine ⟨int,fun t => ?_⟩
  have h := integral_mono (int t) (((sx.integrable_exp_mul t).const_mul a).add ((sy.integrable_exp_mul t).const_mul b)) (point t)
  change (∫ w,exp (t*(a*X w+b*Y w)) ∂μ) ≤ ∫ w,a*exp (t*X w)+b*exp (t*Y w) ∂μ at h
  rw [integral_add ((sx.integrable_exp_mul t).const_mul a) ((sy.integrable_exp_mul t).const_mul b),integral_const_mul,integral_const_mul] at h
  refine h.trans ?_
  calc
    _ ≤ a*exp ((c:ℝ)*t^2/2)+b*exp ((c:ℝ)*t^2/2) := add_le_add (mul_le_mul_of_nonneg_left (sx.mgf_le t) ha) (mul_le_mul_of_nonneg_left (sy.mgf_le t) hb)
    _ = _ := by rw [←add_mul,sum,one_mul]

private theorem bounded_proxy {R : Ω→ℝ} {h : ℝ} (hp : 0<h) (mr : Measurable R)
    (hr : ∀ w,|R w|≤h) (zero : ∫ w,R w ∂μ=0) : HasSubgaussianMGF R (sqNN h) μ := by
  refine ⟨fun t => ?_,fun t => ?_⟩
  · apply (integrable_const (exp (|t| * h))).mono' (measurable_const.mul mr).exp.aestronglyMeasurable
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr w) (abs_nonneg t))
  · simpa [mgf,sqNN,mul_pow] using BoundedDifferences.bounded_centered_mgf μ R mr hp hr zero t

/-- Adding a possibly dependent centered rounding error of amplitude h
increases the sub-Gaussian scale by at most h. The contraction in the
conclusion restores the starting scale exactly. -/
theorem calibrated_rounding {X R : Ω→ℝ} {η h : ℝ} (ep : 0<η) (hp : 0<h)
    (mx : Measurable X) (mr : Measurable R) (sx : HasSubgaussianMGF X (sqNN η) μ)
    (bound : ∀ w,|R w|≤h) (zero : ∫ w,R w ∂μ=0) :
    HasSubgaussianMGF (fun w => (η/(η+h))*(X w+R w)) (sqNN η) μ := by
  let Z (w : Ω) := η/h*R w
  have sz := scale_mgf (bounded_proxy hp mr bound zero) (η/h)
  have scale : sqNN (η/h)*sqNN h=sqNN η := by apply NNReal.eq; change (η/h)^2*h^2=η^2; field_simp
  rw [scale] at sz
  have eq : η/(η+h)+h/(η+h)=1 := by rw [←add_div,div_self (by positivity : η+h≠0)]
  have hmix := convex_proxy (by positivity : 0≤η/(η+h)) (by positivity : 0≤h/(η+h)) eq mx (measurable_const.mul mr) sx sz
  exact hmix.congr (ae_of_all _ fun w => by dsimp only; field_simp; ring)

def roundDown (h x : ℝ) : ℝ := h*(⌊x/h⌋:ℤ)

theorem roundDown_error {h : ℝ} (hp : 0<h) (x : ℝ) : roundDown h x-x ∈ Icc (-h) 0 := by
  have l := (le_div_iff₀ hp).mp (Int.floor_le (x/h))
  have u := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/h))
  dsimp [roundDown]; constructor <;> linarith

/-- On a finite rational grid with rational atom weights the centering term
is rational. This theorem controls the proxy before using those weights. -/
theorem roundDown_centered {X : Ω→ℝ} (mx : Measurable X) (ix : Integrable X μ)
    (mean : ∫ w,X w ∂μ=0) {η h : ℝ} (ep : 0<η) (hp : 0<h)
    (sg : HasSubgaussianMGF X (sqNN η) μ) :
    let Y := fun w => roundDown h (X w)
    let m := ∫ w,Y w ∂μ
    HasSubgaussianMGF (fun w => η/(η+h)*(Y w-m)) (sqNN η) μ ∧
    (∀ w,|(Y w-m)-X w|≤h) := by
  let Y := fun w => roundDown h (X w)
  let e := fun w => Y w-X w
  have my : Measurable Y := by
    apply measurable_const.mul
    exact (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (mx.div_const h).floor
  have me : Measurable e := my.sub mx
  have range (w : Ω) := roundDown_error hp (X w)
  have iE : Integrable e μ := (integrable_const h).mono' me.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨(range w).1,(range w).2.trans hp.le⟩)
  have yi : Integrable Y μ := (ix.add iE).congr (ae_of_all _ fun w => by dsimp [e]; ring)
  let m := ∫ w,Y w ∂μ
  have mEq : (∫ w,e w ∂μ)=m := by simp [e,integral_sub yi ix,mean,m]
  have low := integral_mono (integrable_const (-h)) iE (fun w => (range w).1)
  have high := integral_mono iE (integrable_const 0) (fun w => (range w).2)
  change (∫ w, -h ∂μ)≤∫ w,e w ∂μ at low
  change (∫ w,e w ∂μ)≤∫ w,(0:ℝ) ∂μ at high
  rw [mEq,integral_const] at low high
  simp only [measureReal_univ_eq_one,one_smul] at low high
  let R := fun w => e w-m
  have br (w) : |R w|≤h := by
    have a : -h≤e w := (range w).1
    have b : e w≤0 := (range w).2
    dsimp only [R]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have zr : (∫ w,R w ∂μ)=0 := by simp [R,integral_sub iE (integrable_const _),mEq]
  have iden (w) : X w+R w=Y w-m := by dsimp [R,e]; ring
  refine ⟨(calibrated_rounding ep hp mx (me.sub_const _) sg br zr).congr (ae_of_all _ fun w => by dsimp only; rw [iden]),?_⟩
  intro w
  change |Y w-m-X w|≤h
  rw [show Y w-m-X w=R w by dsimp [R,e]; ring]
  exact br w

end
end GameUniqueness.EquilibriumCertificates.NoiseGrid
