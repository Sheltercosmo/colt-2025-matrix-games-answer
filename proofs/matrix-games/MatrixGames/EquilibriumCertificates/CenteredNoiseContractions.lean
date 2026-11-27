import MatrixGames.EquilibriumCertificates.AdaptiveExperiment

/-! # Centering a clipped observation preserves its sub-Gaussian proxy

A monotone bounded transform and its monotone residual have positively
associated exponentials. Centering the transform therefore contracts its
moment-generating function at every tilt, including negative tilts.
-/

namespace MatrixGames.EquilibriumCertificates.NoiseApproximation
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The integral form of positive association on a linearly ordered sample. -/
theorem associated_product (f g : Ω→ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hp : Integrable (fun x => f x*g x) P) (order : ∀ x y,0 ≤ (f x-f y)*(g x-g y)) :
    (∫ x,f x ∂P)*(∫ x,g x ∂P) ≤ ∫ x,f x*g x ∂P := by
  have point x : 0 ≤ f x*g x - f x*(∫ y,g y ∂P) - g x*(∫ y,f y ∂P) + ∫ y,f y*g y ∂P := by
    have non (y : Ω) : 0 ≤ f x*g x - f x*g y - g x*f y + f y*g y := by nlinarith only [order x y]
    have h := integral_nonneg (μ:=P) (f:=fun y => f x*g x - f x*g y - g x*f y + f y*g y) non
    dsimp only at h
    rw [integral_add (f:=fun y => f x*g x-f x*g y-g x*f y) (((integrable_const (f x*g x)).sub (hg.const_mul (f x))).sub (hf.const_mul (g x))) hp,
      integral_sub (f:=fun y => f x*g x-f x*g y) ((integrable_const _).sub (hg.const_mul _)) (hf.const_mul _),
      integral_sub (integrable_const _) (hg.const_mul _),integral_const_mul,integral_const_mul] at h
    simpa only [integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] using h
  have h := integral_nonneg (μ:=P) (f:=fun x => f x*g x - f x*(∫ y,g y ∂P) - g x*(∫ y,f y ∂P) + ∫ y,f y*g y ∂P) point
  dsimp only at h
  rw [integral_add (f:=fun x => f x*g x-f x*(∫ y,g y ∂P)-g x*(∫ y,f y ∂P)) ((hp.sub (hf.mul_const _)).sub (hg.mul_const _)) (integrable_const _),
    integral_sub (f:=fun x => f x*g x-f x*(∫ y,g y ∂P)) (hp.sub (hf.mul_const _)) (hg.mul_const _),
    integral_sub hp (hf.mul_const _),integral_mul_const,integral_mul_const] at h
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at h
  linarith

private theorem exp_order (f g : ℝ→ℝ) (hf : Monotone f) (hg : Monotone g) (t x y : ℝ) :
    0 ≤ (exp (t*f x)-exp (t*f y))*(exp (t*g x)-exp (t*g y)) := by
  have dir (u v : ℝ) (h : u≤v) :
      (exp (t*f u)≤exp (t*f v) ∧ exp (t*g u)≤exp (t*g v)) ∨
      (exp (t*f v)≤exp (t*f u) ∧ exp (t*g v)≤exp (t*g u)) := by
    rcases le_total 0 t with ht|ht
    · exact .inl ⟨exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf h) ht),exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg h) ht)⟩
    · exact .inr ⟨exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hf h) ht),exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hg h) ht)⟩
  rcases le_total x y with h|h
  · rcases dir x y h with z|z
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr z.1) (sub_nonpos.mpr z.2)
    · exact mul_nonneg (sub_nonneg.mpr z.1) (sub_nonneg.mpr z.2)
  · rcases dir y x h with z|z
    · exact mul_nonneg (sub_nonneg.mpr z.1) (sub_nonneg.mpr z.2)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr z.1) (sub_nonpos.mpr z.2)

theorem centered_contraction {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (proxy : HasSubgaussianMGF id c μ) (mean : ∫ x,x ∂μ=0) (f : ℝ→ℝ) (mf : Measurable f)
    (mono : Monotone f) (residual : Monotone (fun x => x-f x)) (M : ℝ) (bound : ∀ x,|f x|≤M) :
    HasSubgaussianMGF (fun x => f x-∫ y,f y ∂μ) c μ := by
  let m := ∫ y,f y ∂μ
  let Y := fun x => f x-m
  let R := fun x => x-Y x
  have yf : Measurable Y := mf.sub_const _
  have rf : Measurable R := measurable_id.sub yf
  have yi : Integrable f μ := (integrable_const M).mono' mf.aestronglyMeasurable (ae_of_all _ bound)
  have iy : Integrable Y μ := yi.sub (integrable_const _)
  have ix : Integrable (fun x : ℝ => x) μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0)
      (proxy.integrable_exp_mul 1) (proxy.integrable_exp_mul (-1)) 1
  have ir : Integrable R μ := ix.sub iy
  have yr : ∫ x,Y x ∂μ=0 := by simp [Y,m,integral_sub yi (integrable_const _)]
  have rr : ∫ x,R x ∂μ=0 := by simp [R,integral_sub ix iy,mean,yr]
  have ybound x : |Y x| ≤ M+|m| := (abs_sub _ _).trans (add_le_add_right (bound x) _)
  have tiltBound t x : exp (t*Y x) ≤ exp (|t| * (M+|m|)) := by
    apply exp_le_exp.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ybound x) (abs_nonneg t)
  have yint t : Integrable (fun x => exp (t*Y x)) μ := by
    apply (integrable_const (exp (|t| * (M+|m|)))).mono' ((measurable_const.mul yf).exp.aestronglyMeasurable)
    exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using tiltBound t x
  have ri t : Integrable (fun x => exp (t*R x)) μ := by
    have ref : Integrable (fun x : ℝ => exp ((-t)*Y x)*exp (t*x)) μ :=
      (proxy.integrable_exp_mul t).bdd_mul ((measurable_const.mul yf).exp.aestronglyMeasurable)
        ⟨exp (|t| * (M+|m|)),fun x => by simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using tiltBound (-t) x⟩
    exact ref.congr (ae_of_all _ fun x => by dsimp [R]; rw [←exp_add]; congr 1; ring)
  refine ⟨yint,fun t => ?_⟩
  have ymono : Monotone Y := fun _ _ h => sub_le_sub_right (mono h) _
  have rmono : Monotone R := by
    intro a b h; dsimp [R,Y]
    have r : a-f a≤b-f b := residual h
    linarith
  have mult x : exp (t*Y x)*exp (t*R x)=exp (t*x) := by rw [←exp_add]; dsimp [R]; congr 1; ring
  have prodint : Integrable (fun x => exp (t*Y x)*exp (t*R x)) μ := by
    simp only [mult]; exact proxy.integrable_exp_mul _
  have assoc := associated_product _ _ (yint t) (ri t) prodint (exp_order Y R ymono rmono t)
  simp only [mult] at assoc
  have jensen : 1 ≤ ∫ x,exp (t*R x) ∂μ := by
    have bnd := integral_mono ((ir.const_mul t).add (integrable_const 1)) (ri t) (fun x => add_one_le_exp (t*R x))
    simpa [integral_add (ir.const_mul t) (integrable_const 1),integral_const_mul,rr] using bnd
  have non := integral_nonneg (μ:=μ) (f:=fun x => exp (t*Y x)) (fun x => (exp_pos (t*Y x)).le)
  have leprod : (∫ x,exp (t*Y x) ∂μ) ≤ (∫ x,exp (t*Y x) ∂μ)*(∫ x,exp (t*R x) ∂μ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left jensen non
  exact leprod.trans
    (assoc.trans (proxy.mgf_le t))

/-- Winsorization at two finite cutoffs followed by centering. -/
def clip (r x : ℝ) := max (-r) (min r x)

theorem clipped_proxy {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (proxy : HasSubgaussianMGF id c μ) (mean : ∫ x,x ∂μ=0) {r : ℝ} (hr : 0≤r) :
    HasSubgaussianMGF (fun x => clip r x-∫ y,clip r y ∂μ) c μ := by
  refine centered_contraction proxy mean (clip r) (by unfold clip; fun_prop)
    (fun _ _ h => max_le_max_left _ (min_le_min_left _ h)) ?_ r ?_
  · intro a b h
    dsimp only [clip]
    simp only [min_def,max_def]
    split_ifs <;> linarith
  · intro x
    unfold clip
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

end
end MatrixGames.EquilibriumCertificates.NoiseApproximation
