import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Finite tests for a sub-Gaussian scale on bounded support

At small tilts a second moment and an explicit cubic remainder control the
moment-generating function. At large tilts the support bound suffices. A
finite mesh covers the remaining compact interval, with an explicit budget
for passing from a grid point to the desired tilt.
-/

namespace GameUniqueness.EquilibriumCertificates.FiniteNoiseScale
open Finset Real Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def moment (p x : I→ℝ) (t : ℝ) := ∑ i,p i*exp (t*x i)
def second (p x : I→ℝ) := ∑ i,p i*(x i)^2

private theorem exp_upper {y : ℝ} (hy : |y|≤1) :
    exp y ≤ 1+y+y^2/2+|y|^3 := by
  have h := Real.exp_bound (n:=3) hy (by norm_num)
  norm_num [sum_range_succ] at h
  have a := (le_abs_self _).trans h
  nlinarith only [a,show 0≤|y|^3 by positivity]

theorem small_tilt {p x : I→ℝ} (nn : ∀ i,0≤p i) (total : ∑ i,p i=1)
    (mean : ∑ i,p i*x i=0) {M u c : ℝ} (bound : ∀ i,|x i|≤M)
    (span : u*M≤1) (variance : second p x+2*u*M^3≤c) {t : ℝ} (small : |t|≤u) :
    moment p x t≤exp (c*t^2/2) := by
  have hp i : |t*x i|≤1 := by rw [abs_mul]; exact (mul_le_mul small (bound i) (abs_nonneg _) ((abs_nonneg t).trans small)).trans span
  have cub i : |t*x i|^3 ≤ t^2*(u*M^3) := by
    rw [abs_mul,mul_pow,show |t|^3=t^2*|t| by rw [pow_succ,sq_abs]]
    have b := mul_le_mul small (pow_le_pow_left₀ (abs_nonneg _) (bound i) 3) (by positivity) ((abs_nonneg _).trans small)
    nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg t)]
  have each i : p i*exp (t*x i) ≤ p i+t*(p i*x i)+(t^2/2)*(p i*x i^2)+(t^2*(u*M^3))*p i := by
    have h := (exp_upper (hp i)).trans (add_le_add_left (cub i) _)
    nlinarith only [mul_le_mul_of_nonneg_left h (nn i)]
  have b := sum_le_sum (s:=univ) fun i _ => each i
  simp only [sum_add_distrib,←mul_sum,total,mean,mul_zero,add_zero,mul_one] at b
  have sv := mul_le_mul_of_nonneg_right variance (sq_nonneg t)
  have ee := add_one_le_exp (c*t^2/2)
  change (∑ i,p i*exp (t*x i))≤_
  unfold second at sv
  linarith only [b,sv,ee]

theorem translate {p x : I→ℝ} (nn : ∀ i,0≤p i) {M : ℝ} (bound : ∀ i,|x i|≤M) (s t : ℝ) :
    moment p x t ≤ exp (M*|t-s|)*moment p x s := by
  rw [moment,moment,mul_sum]
  apply sum_le_sum
  intro i _
  have e : t*x i≤M*|t-s|+s*x i := by
    have b := (le_abs_self ((t-s)*x i)).trans_eq (abs_mul _ _)
    nlinarith only [b,mul_le_mul_of_nonneg_left (bound i) (abs_nonneg (t-s))]
  have h := exp_le_exp.mpr e
  rw [exp_add] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (nn i)]

theorem large_tilt {p x : I→ℝ} (nn : ∀ i,0≤p i) (total : ∑ i,p i=1) {M c t : ℝ}
    (bound : ∀ i,|x i|≤M) (large : 2*M≤c*|t|) :
    moment p x t≤exp (c*t^2/2) := by
  have h := translate nn bound 0 t
  simp only [moment,zero_mul,exp_zero,mul_one,total,sub_zero] at h
  apply h.trans (exp_le_exp.mpr ?_)
  have k := mul_le_mul_of_nonneg_right large (abs_nonneg t)
  rw [show c*|t| * |t|=c*t^2 by rw [mul_assoc,←sq,sq_abs]] at k
  linarith

/-- Finite certification at every real tilt, given an inner variance allowance
on the mesh and a larger outer variance allowance for output. -/
theorem certify {p x : I→ℝ} (nn : ∀ i,0≤p i) (total : ∑ i,p i=1) (mean : ∑ i,p i*x i=0)
    {M u T h c d : ℝ} (Mb : 0≤M) (up : 0<u) (hp : 0≤h) (cp : 0≤c) (loose : c≤d)
    (bound : ∀ i,|x i|≤M) (small : u*M≤1) (variance : second p x+2*u*M^3≤d)
    (large : 2*M≤d*T) (slack : h*(2*M+c*(2*T+h))≤(d-c)*u^2)
    (G : Finset ℚ) (mesh : ∀ t : ℝ, u≤|t| → |t|≤T → ∃ q∈G,|t-(q:ℝ)|≤h)
    (tests : ∀ q∈G,moment p x q≤exp (c*(q:ℝ)^2/2)) :
    ∀ t,moment p x t≤exp (d*t^2/2) := by
  intro t
  rcases le_total |t| u with near|lo
  · exact small_tilt nn total mean bound small variance near
  rcases le_total T |t| with far|hi
  · exact large_tilt nn total bound (large.trans (mul_le_mul_of_nonneg_left far (cp.trans loose)))
  obtain ⟨q,hq,close⟩ := mesh t lo hi
  have qm : |(q:ℝ)|≤|t|+h := by
    have a := abs_add_le t ((q:ℝ)-t)
    rw [show t+((q:ℝ)-t)=(q:ℝ) by ring,abs_sub_comm (q:ℝ) t] at a
    linarith
  have qs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤|t|+h)).mpr qm
  rw [sq_abs] at qs
  have tt := (sq_le_sq₀ up.le (abs_nonneg t)).mpr lo
  rw [sq_abs] at tt
  have bridge : M*|t-(q:ℝ)|+c*(q:ℝ)^2/2 ≤ d*t^2/2 := by
    have b := mul_le_mul_of_nonneg_left qs cp
    rw [add_sq,sq_abs] at b
    have g := mul_le_mul_of_nonneg_left tt (sub_nonneg.mpr loose)
    have a := mul_le_mul_of_nonneg_right hi (mul_nonneg cp hp)
    nlinarith only [b,g,a,slack,mul_le_mul_of_nonneg_left close Mb,sq_abs t]
  refine (translate nn bound q t).trans ((mul_le_mul_of_nonneg_left (tests q hq) (exp_pos _).le).trans ?_)
  rw [←exp_add]
  exact exp_le_exp.mpr bridge

end
end GameUniqueness.EquilibriumCertificates.FiniteNoiseScale
