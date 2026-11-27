import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Log-sum-exp smoothing for finite min-max problems and derivative control
along one scalar coordinate of the payoff matrix. -/
namespace GameUniqueness.SmoothMinimax

open scoped BigOperators
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def soft (β : ℝ) (f : I → ℝ) : ℝ := Real.log (∑ i, Real.exp (β * f i)) / β

def smoothMinMax (α β : ℝ) (f : I → J → ℝ) : ℝ :=
  soft (-α) (fun i => soft β (f i))

def finiteMinMax [Nonempty I] [Nonempty J] (f : I → J → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => Finset.univ.sup' Finset.univ_nonempty (f i))

private theorem soft_lower {β : ℝ} (hβ : 0 < β) (f : I → ℝ) (i : I) : f i ≤ soft β f := by
  apply (le_div_iff₀ hβ).mpr
  rw [mul_comm]
  rw [← Real.log_exp (β*f i)]
  apply Real.log_le_log (Real.exp_pos _)
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos (β*f j)).le) (Finset.mem_univ i)

private theorem soft_upper [Nonempty I] {β : ℝ} (hβ : 0 < β) (f : I → ℝ) {M : ℝ}
    (hf : ∀ i, f i ≤ M) : soft β f ≤ M + Real.log (Fintype.card I) / β := by
  have hcard : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hZ : 0 < ∑ i, Real.exp (β*f i) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hs : (∑ i, Real.exp (β*f i)) ≤ Fintype.card I * Real.exp (β*M) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset I))
      (fun i _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf i) hβ.le))
  have he := Real.log_le_log hZ hs
  rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  unfold soft
  apply (div_le_iff₀ hβ).mpr
  field_simp [hβ.ne']
  linarith

private theorem soft_neg (α : ℝ) (f : I → ℝ) :
    soft (-α) f = -soft α (fun i => -f i) := by simp [soft,div_neg]

/-- The lower and upper approximation errors depend separately on the two
net cardinalities and the two positive smoothing parameters. -/
theorem smooth_minmax_bounds [Nonempty I] [Nonempty J] (f : I → J → ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    finiteMinMax f - Real.log (Fintype.card I) / α ≤ smoothMinMax α β f ∧
    smoothMinMax α β f ≤ finiteMinMax f + Real.log (Fintype.card J) / β := by
  classical
  let M := fun i => Finset.univ.sup' Finset.univ_nonempty (f i)
  have h (i : I) := Finset.sup'_le Finset.univ_nonempty (f i)
    (fun j _ => soft_lower hβ (f i) j)
  have hl : ∀ i, -(soft β (f i)) ≤ -(finiteMinMax f) := fun i =>
    neg_le_neg ((Finset.inf'_le M (Finset.mem_univ i)).trans (h i))
  have H := soft_upper hα _ hl
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M
  have he' : finiteMinMax f = M i := he
  have HU := soft_upper hβ (f i) (M := M i) (fun j =>
    Finset.le_sup' (f i) (Finset.mem_univ j))
  have HD := soft_lower hα (fun i => -soft β (f i)) i
  rw [smoothMinMax, soft_neg]
  change soft β (f i) ≤ M i + _ at HU
  rw [← he'] at HU
  constructor <;> linarith

private structure Jet where
  f : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  ddd : ℝ → ℝ
  h₁ (x) : HasDerivAt f (d x) x
  h₂ (x) : HasDerivAt d (dd x) x
  h₃ (x) : HasDerivAt dd (ddd x) x

private def linearJet (a b : ℝ) : Jet where
  f x := a+b*x
  d _ := b
  dd _ := 0
  ddd _ := 0
  h₁ x := by simpa using ((hasDerivAt_id x).const_mul b).const_add a
  h₂ x := hasDerivAt_const .. 
  h₃ x := hasDerivAt_const ..

private def expJet (β : ℝ) (p : Jet) : Jet where
  f x := Real.exp (β*p.f x)
  d x := Real.exp (β*p.f x) * (β*p.d x)
  dd x := Real.exp (β*p.f x) * ((β*p.d x)^2 + β*p.dd x)
  ddd x := Real.exp (β*p.f x) * ((β*p.d x)^3 + 3*(β*p.d x)*(β*p.dd x) + β*p.ddd x)
  h₁ x := ((p.h₁ x).const_mul β).exp
  h₂ x := by
    convert (((p.h₁ x).const_mul β).exp.mul ((p.h₂ x).const_mul β)) using 1
    ring
  h₃ x := by
    convert (((p.h₁ x).const_mul β).exp.mul
      ((((p.h₂ x).const_mul β).pow 2).add ((p.h₃ x).const_mul β))) using 1
    ring

private def sumJet (p : I → Jet) : Jet where
  f x := ∑ i, (p i).f x
  d x := ∑ i, (p i).d x
  dd x := ∑ i, (p i).dd x
  ddd x := ∑ i, (p i).ddd x
  h₁ x := HasDerivAt.sum fun i _ => (p i).h₁ x
  h₂ x := HasDerivAt.sum fun i _ => (p i).h₂ x
  h₃ x := HasDerivAt.sum fun i _ => (p i).h₃ x

private def logJet (β : ℝ) (p : Jet) (hp : ∀ x, p.f x ≠ 0) : Jet where
  f x := Real.log (p.f x)/β
  d x := (p.d x/p.f x)/β
  dd x := ((p.dd x/p.f x) - (p.d x/p.f x)^2)/β
  ddd x := ((p.ddd x/p.f x) - 3*(p.d x/p.f x)*(p.dd x/p.f x) + 2*(p.d x/p.f x)^3)/β
  h₁ x := ((p.h₁ x).log (hp x)).div_const β
  h₂ x := by
    convert (((p.h₂ x).div (p.h₁ x) (hp x)).div_const β) using 1
    congr 1
    field_simp [hp x]
    ring
  h₃ x := by
    convert ((((p.h₃ x).div (p.h₁ x) (hp x)).sub
      (((p.h₂ x).div (p.h₁ x) (hp x)).pow 2)).div_const β) using 1
    congr 1
    field_simp [hp x]
    ring

private def softJet [Nonempty I] (β : ℝ) (p : I → Jet) : Jet :=
  logJet β (sumJet fun i => expJet β (p i)) fun _ =>
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

private theorem jet_deriv₃ (p : Jet) (x : ℝ) : iteratedDeriv 3 p.f x = p.ddd x := by
  have h₁ : deriv p.f = p.d := funext (fun t => (p.h₁ t).deriv)
  have h₂ : deriv p.d = p.dd := funext (fun t => (p.h₂ t).deriv)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h₁, h₂, (p.h₃ x).deriv]

private theorem weighted_ratio {w v : I → ℝ} {M : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (hv : ∀ i, |v i| ≤ M) :
    |(∑ i, w i * v i)/(∑ i, w i)| ≤ M := by
  rw [abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  calc
    _ ≤ ∑ i, |w i*v i| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ i, w i*M := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hv i) (hw i)
    _ = _ := by rw [← Finset.sum_mul,mul_comm]

private theorem softJet_bounds [Nonempty I] (β : ℝ) (hβ : β ≠ 0)
    (p : I → Jet) (x : ℝ) {A B C : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hd : ∀ i, |(p i).d x| ≤ A) (hdd : ∀ i, |(p i).dd x| ≤ B)
    (hddd : ∀ i, |(p i).ddd x| ≤ C) :
    |(softJet β p).d x| ≤ A ∧ |(softJet β p).dd x| ≤ B+2*|β| *A^2 ∧
      |(softJet β p).ddd x| ≤ C+6*|β| *A*B+6*|β| ^2*A^3 := by
  let k := |β|
  have hk : 0 < k := abs_pos.mpr hβ
  let w := fun i => Real.exp (β * (p i).f x)
  have hw : ∀ i, 0 ≤ w i := fun i => (Real.exp_pos _).le
  have hs : 0 < ∑ i, w i := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let P := sumJet fun i => expJet β (p i)
  let R := P.d x / P.f x
  let T := P.dd x / P.f x
  let U := P.ddd x / P.f x
  have ha (i) : |β*(p i).d x| ≤ k*A := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd i) hk.le
  have hb (i) : |β*(p i).dd x| ≤ k*B := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdd i) hk.le
  have hc (i) : |β*(p i).ddd x| ≤ k*C := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hddd i) hk.le
  have hR : |R| ≤ k*A := weighted_ratio hw hs ha
  have hT : |T| ≤ (k*A)^2+k*B := by
    apply weighted_ratio hw hs
    intro i
    apply (abs_add_le ..).trans
    rw [abs_pow]
    gcongr
    · exact ha i
    · exact hb i
  have hU : |U| ≤ (k*A)^3+3*(k*A)*(k*B)+k*C := by
    apply weighted_ratio hw hs
    intro i
    apply (abs_add_le ..).trans
    apply add_le_add _ (hc i)
    apply (abs_add_le ..).trans
    simp only [abs_pow, abs_mul (3 : ℝ) _, abs_mul ((3 : ℝ)*_) _, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    gcongr <;> first | exact ha i | exact hb i
  change |R/β| ≤ A ∧ |(T-R^2)/β| ≤ B+2*k*A^2 ∧ |(U-3*R*T+2*R^3)/β| ≤ C+6*k*A*B+6*k^2*A^3
  simp only [abs_div]
  refine ⟨(div_le_iff₀ hk).mpr (hR.trans_eq (mul_comm _ _)),?_,?_⟩
  · apply (div_le_iff₀ hk).mpr
    calc
      |T-R^2| ≤ |T| + |R| ^2 := by
        rw [← abs_pow, ← abs_neg (R ^ (2 : ℕ)), sub_eq_add_neg]
        apply abs_add_le
      _ ≤ ((k*A)^2+k*B)+(k*A)^2 := by gcongr
      _ = _ := by ring
  · apply (div_le_iff₀ hk).mpr
    calc
      |U-3*R*T+2*R^3| ≤ |U| + 3*|R| *|T| + 2*|R| ^3 := by
        apply (abs_add_le ..).trans
        have h := abs_add_le U (-(3*R*T))
        simp only [abs_mul,abs_neg,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at h ⊢
        norm_num [sub_eq_add_neg] at h ⊢
        linarith
      _ ≤ ((k*A)^3+3*(k*A)*(k*B)+k*C)+3*(k*A)*((k*A)^2+k*B)+2*(k*A)^3 := by gcongr
      _ = _ := by ring

/-- With absolute slopes bounded by A, the third derivative along one
payoff coordinate has a bound independent of the net sizes and offsets. -/
theorem coordinate_third_derivative [Nonempty I] [Nonempty J] {α β A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 ≤ A) (offset slope : I → J → ℝ)
    (h : ∀ i j, |slope i j| ≤ A) (x : ℝ) :
    |iteratedDeriv 3 (fun t => smoothMinMax α β (fun i j => offset i j + slope i j*t)) x| ≤
      6*(α+β)^2*A^3 := by
  let p := fun i j => linearJet (offset i j) (slope i j)
  let q := fun i => softJet β (p i)
  have hj (i) : |(q i).d x| ≤ A ∧ |(q i).dd x| ≤ 2*β*A^2 ∧ |(q i).ddd x| ≤ 6*β^2*A^3 := by
    have hh := softJet_bounds β hβ.ne' (p i) x hA (le_refl (0:ℝ)) (h i)
      (fun _ => (abs_zero.le : |(0:ℝ)| ≤ 0)) (fun _ => (abs_zero.le : |(0:ℝ)| ≤ 0))
    simpa [q,abs_of_pos hβ] using hh
  have hh := softJet_bounds (-α) (neg_ne_zero.mpr hα.ne') q x hA (by positivity : 0 ≤ 2*β*A^2)
    (fun i => (hj i).1) (fun i => (hj i).2.1) (fun i => (hj i).2.2)
  change |iteratedDeriv 3 (softJet (-α) q).f x| ≤ _
  rw [jet_deriv₃]
  apply hh.2.2.trans_eq
  rw [abs_neg,abs_of_pos hα]
  ring

private theorem jet_taylor (p : Jet) (x : ℝ) :
    ∃ z : ℝ, p.f x - (p.f 0 + p.d 0*x + p.dd 0*x^2/2) = p.ddd z*x^3/6 := by
  let a := p.d 0*x
  let b := p.dd 0*x^2/2
  let k := p.f x - (p.f 0 + a + b)
  let f := fun t => p.f (x*t) - p.f 0 - a*t - b*t^2 - k*t^3
  let d := fun t => p.d (x*t)*x - a - 2*b*t - 3*k*t^2
  let e := fun t => p.dd (x*t)*x^2 - 2*b - 6*k*t
  let v := fun t => p.ddd (x*t)*x^3 - 6*k
  have hm (t : ℝ) : HasDerivAt (fun s => x*s) x t := by simpa using (hasDerivAt_id t).const_mul x
  have hd (t) : HasDerivAt f (d t) t := by
    convert (((((p.h₁ (x*t)).comp t (hm t)).sub_const (p.f 0)).sub
      ((hasDerivAt_id t).const_mul a)).sub (((hasDerivAt_id t).pow 2).const_mul b)).sub
      (((hasDerivAt_id t).pow 3).const_mul k) using 1
    dsimp [d]; ring
  have he (t) : HasDerivAt d (e t) t := by
    convert (((((p.h₂ (x*t)).comp t (hm t)).mul_const x).sub_const a).sub
      ((hasDerivAt_id t).const_mul (2*b))).sub (((hasDerivAt_id t).pow 2).const_mul (3*k)) using 1
    dsimp [e]; ring
  have hv (t) : HasDerivAt e (v t) t := by
    convert ((((p.h₃ (x*t)).comp t (hm t)).mul_const (x^2)).sub_const (2*b)).sub
      ((hasDerivAt_id t).const_mul (6*k)) using 1
    dsimp [v]; ring
  have rolle (g g' : ℝ → ℝ) (h : ∀ t, HasDerivAt g (g' t) t) {y : ℝ}
      (hy : 0 < y) (eq : g 0 = g y) : ∃ s ∈ Set.Ioo 0 y, g' s = 0 := by
    obtain ⟨s,hs,hz⟩ := exists_deriv_eq_zero hy (continuous_iff_continuousAt.mpr
      (fun t => (h t).continuousAt)).continuousOn eq
    exact ⟨s,hs,(h s).deriv.symm.trans hz⟩
  obtain ⟨s,hs,hs'⟩ := rolle f d hd zero_lt_one (by simp [f,k]; ring)
  obtain ⟨t,ht,ht'⟩ := rolle d e he hs.1 (by rw [hs']; simp [d,a])
  obtain ⟨y,_,hy⟩ := rolle e v hv ht.1 (by rw [ht']; simp [e,b]; ring)
  refine ⟨x*y,?_⟩
  dsimp only [v,k,a,b] at hy
  linarith

/-- The quadratic Taylor polynomial along any payoff coordinate has a
cubic error uniform over the offsets and both finite direction sets. -/
theorem coordinate_taylor [Nonempty I] [Nonempty J] {α β A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 ≤ A) (offset slope : I → J → ℝ)
    (h : ∀ i j, |slope i j| ≤ A) (x : ℝ) :
    let f := fun t => smoothMinMax α β (fun i j => offset i j + slope i j*t)
    |f x - (f 0 + deriv f 0*x + iteratedDeriv 2 f 0*x^2/2)| ≤
      (α+β)^2*A^3*|x| ^3 := by
  let p := softJet (-α) (fun i => softJet β (fun j => linearJet (offset i j) (slope i j)))
  have h₁ : deriv p.f = p.d := funext (fun t => (p.h₁ t).deriv)
  have h₂ : iteratedDeriv 2 p.f = p.dd := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h₁]
    exact funext (fun t => (p.h₂ t).deriv)
  change |p.f x - (p.f 0 + deriv p.f 0*x + iteratedDeriv 2 p.f 0*x^2/2)| ≤ _
  rw [h₁,h₂]
  obtain ⟨z,hz⟩ := jet_taylor p x
  rw [hz,abs_div,abs_mul,abs_pow]
  have H := coordinate_third_derivative hα hβ hA offset slope h z
  change |iteratedDeriv 3 p.f z| ≤ _ at H
  rw [jet_deriv₃] at H
  have hh := mul_le_mul_of_nonneg_right H (show 0 ≤ |x| ^3 by positivity)
  norm_num
  linarith

open MeasureTheory

theorem lower_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Integrable (fun t : ℝ => |t| ^ 3) μ) :
    Integrable (fun t : ℝ => t) μ ∧ Integrable (fun t : ℝ => t^2) μ := by
  have hd := (integrable_const (1:ℝ)).add h
  have bound (x : ℝ) : |x| ≤ 1 + |x| ^3 ∧ x^2 ≤ 1 + |x| ^3 := by
    rw [← sq_abs]
    by_cases hx : |x| ≤ 1
    · have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
      constructor <;> nlinarith [pow_nonneg (abs_nonneg x) 3]
    · have h₁ := mul_le_mul_of_nonneg_right (le_of_not_ge hx) (abs_nonneg x)
      have h₂ := mul_le_mul_of_nonneg_right (le_of_not_ge hx) (sq_nonneg |x|)
      constructor <;> nlinarith
  refine ⟨hd.mono' measurable_id.aestronglyMeasurable (ae_of_all _ (fun x => (bound x).1)),?_⟩
  apply hd.mono' ((measurable_id.pow_const 2).aestronglyMeasurable)
  exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs,abs_sq] using (bound x).2)

private theorem expected_taylor (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₃ : Integrable (fun x : ℝ => |x| ^ 3) μ) (f : ℝ → ℝ) (hf : Measurable f)
    {a b d K : ℝ} (h : ∀ x : ℝ, |f x-(a+b*x+d*x^2)| ≤ K*|x| ^3) :
    |(∫ x, f x ∂μ) - (a+b*(∫ x : ℝ, x ∂μ)+d*(∫ x : ℝ, x^2 ∂μ))| ≤
      K * ∫ x : ℝ, |x| ^3 ∂μ := by
  let q := fun x : ℝ => a+b*x+d*x^2
  obtain ⟨h₁,h₂⟩ := lower_moments μ h₃
  have hi : Integrable q μ := ((integrable_const a).add (h₁.const_mul b)).add (h₂.const_mul d)
  have hm : Measurable q := by dsimp [q]; fun_prop
  have hr : Integrable (f-q) μ := (h₃.const_mul K).mono' (hf.sub hm).aestronglyMeasurable
    (ae_of_all _ (fun x => h x))
  have hf' : Integrable f μ := by simpa using hr.add hi
  have hq : (∫ x, q x ∂μ) = a+b*(∫ x : ℝ, x ∂μ)+d*(∫ x : ℝ, x^2 ∂μ) := by
    dsimp only [q]
    rw [integral_add (f := fun x : ℝ => a+b*x) (g := fun x : ℝ => d*x^2)
      ((integrable_const a).add (h₁.const_mul b)) (h₂.const_mul d),
      integral_add (f := fun _ : ℝ => a) (g := fun x : ℝ => b*x) (integrable_const a)
      (h₁.const_mul b), integral_const_mul, integral_const_mul]
    simp
  rw [← hq, ← integral_sub hf' hi,← integral_const_mul]
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono hr.norm (h₃.const_mul K) h)

theorem cell_replacement [Nonempty I] [Nonempty J] (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => |x| ^ 3) μ) (hν : Integrable (fun x : ℝ => |x| ^ 3) ν)
    (h₁ : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν)
    (h₂ : (∫ x : ℝ, x^2 ∂μ) = ∫ x : ℝ, x^2 ∂ν)
    {α β A : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA : 0 ≤ A) (off slope : I → J → ℝ)
    (hs : ∀ i j, |slope i j| ≤ A) :
    let f := fun t => smoothMinMax α β (fun i j => off i j + slope i j*t)
    |(∫ t, f t ∂μ)-(∫ t, f t ∂ν)| ≤
      (α+β)^2*A^3*((∫ x : ℝ, |x| ^3 ∂μ)+(∫ x : ℝ, |x| ^3 ∂ν)) := by
  let f := fun t => smoothMinMax α β (fun i j => off i j + slope i j*t)
  have hf : Measurable f := by dsimp [f,smoothMinMax,soft]; fun_prop
  have point (x : ℝ) : |f x - (f 0 + deriv f 0*x + (iteratedDeriv 2 f 0/2)*x^2)| ≤
      (α+β)^2*A^3*|x| ^3 := by
    rw [show (iteratedDeriv 2 f 0/2)*x^2 = iteratedDeriv 2 f 0*x^2/2 by ring]
    exact coordinate_taylor hα hβ hA off slope hs x
  have hu := expected_taylor μ hμ f hf point
  have hv := expected_taylor ν hν f hf point
  rw [h₁,h₂] at hu
  change |(∫ t, f t ∂μ)-(∫ t, f t ∂ν)| ≤ _
  have htri := abs_sub_le (∫ t, f t ∂μ)
    (f 0 + deriv f 0 * (∫ x : ℝ, x ∂ν) + iteratedDeriv 2 f 0 / 2 * (∫ x : ℝ, x^2 ∂ν))
    (∫ t, f t ∂ν)
  rw [abs_sub_comm] at hv
  rw [mul_add]
  exact htri.trans (add_le_add hu hv)

/-- Independent one-cell replacement: the arbitrary law P models all the
other entries, hence the coordinate offsets may be random and dependent.
Only the replaced entry is independent of these offsets. -/
theorem independent_cell_replacement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Nonempty I] [Nonempty J] (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => |x| ^ 3) μ) (hν : Integrable (fun x : ℝ => |x| ^ 3) ν)
    (h₁ : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν)
    (h₂ : (∫ x : ℝ, x^2 ∂μ) = ∫ x : ℝ, x^2 ∂ν)
    {α β A : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA : 0 ≤ A) (off : Ω → I → J → ℝ)
    (slope : I → J → ℝ) (hs : ∀ i j, |slope i j| ≤ A) :
    let f := fun z : Ω × ℝ => smoothMinMax α β (fun i j => off z.1 i j + slope i j*z.2)
    Integrable f (P.prod μ) → Integrable f (P.prod ν) →
    |(∫ z, f z ∂P.prod μ)-(∫ z, f z ∂P.prod ν)| ≤
      (α+β)^2*A^3*((∫ x : ℝ, |x| ^3 ∂μ)+(∫ x : ℝ, |x| ^3 ∂ν)) := by
  intro f fm fn
  rw [integral_prod f fm,integral_prod f fn,← integral_sub fm.integral_prod_left fn.integral_prod_left]
  have bound := norm_integral_le_integral_norm (μ := P)
    (fun ω => (∫ x, f (ω,x) ∂μ)-(∫ x, f (ω,x) ∂ν))
  simp only [Real.norm_eq_abs] at bound
  apply bound.trans
  have h := integral_mono (fm.integral_prod_left.sub fn.integral_prod_left).abs
    (integrable_const ((α+β)^2*A^3*((∫ x : ℝ, |x| ^3 ∂μ)+(∫ x : ℝ, |x| ^3 ∂ν))))
    (fun ω => cell_replacement μ ν hμ hν h₁ h₂ hα hβ hA (off ω) slope hs)
  simpa using h

end
end GameUniqueness.SmoothMinimax
