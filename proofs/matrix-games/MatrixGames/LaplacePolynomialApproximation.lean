import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! A characteristic function can be tested using finite real Laplace
polynomials. The approximation error is uniform with an exponential weight. -/
namespace GameUniqueness.Curtiss
noncomputable section
open Complex

private def step (u : ℝ) : ℂ := 1+I*((Real.exp u:ℂ)-1)

private theorem step_norm (u : ℝ) : ‖step u‖ ≤ Real.exp |u| := by
  calc
    _ ≤ ‖(1:ℂ)‖+‖I*((Real.exp u:ℂ)-1)‖ := norm_add_le _ _
    _ = 1+|Real.exp u-1| := by
      rw [norm_mul,norm_I,one_mul, norm_one,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
    _ ≤ _ := by
      by_cases h : 0 ≤ u
      · rw [abs_of_nonneg h,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h))]; linarith
      · have hu := le_of_not_ge h
        rw [abs_of_nonpos hu,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu))]
        linarith [Real.add_one_le_exp u,Real.add_one_le_exp (-u)]

private theorem remainder (z : ℂ) : ‖exp z - (1+z)‖ ≤ ‖z‖^2*Real.exp ‖z‖ := by
  simpa [Finset.sum_range_succ] using norm_exp_sub_sum_le_norm_mul_exp z 2

private theorem step_diff (u : ℝ) : ‖step u-exp (I*u)‖ ≤ 2*|u|^2*Real.exp |u| := by
  have e : step u-exp (I*u) =
      I*(exp (u:ℂ)-(1+u))-(exp (I*u)-(1+I*u)) := by rw [step,← ofReal_exp]; ring
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  have h₁ := remainder (u:ℂ)
  have h₂ := remainder (I*(u:ℂ))
  simp only [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs] at h₁ h₂
  linarith

private theorem diff_powers (a b : ℂ) (L : ℝ) (hL : 1 ≤ L) (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L)
    (n : ℕ) : ‖a^n-b^n‖ ≤ n*L^n*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1)-b^(n+1) = a*(a^n-b^n)+(a-b)*b^n by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow]
    have x := mul_le_mul ha ih (norm_nonneg _) (zero_le_one.trans hL)
    have y := pow_le_pow_left₀ (norm_nonneg b) hb n
    have z : L^n ≤ L^(n+1) := by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_one.trans hL) n]
    have w := mul_le_mul_of_nonneg_left (y.trans z) (norm_nonneg (a-b))
    exact (add_le_add x w).trans_eq (by push_cast; rw [pow_succ]; ring)

def laplacePoly (m : ℕ) (x : ℝ) := (step (x/((m+1:ℕ):ℝ)))^(m+1)

theorem approx_phase (m : ℕ) (x : ℝ) :
    ‖laplacePoly m x-exp (I*x)‖ ≤ (2/((m+1:ℕ):ℝ))*Real.exp (4*|x|) := by
  let N := m+1
  have hN : 1 ≤ (N:ℝ) := by dsimp [N]; push_cast; linarith
  have hp : 0 < (N:ℝ) := by linarith
  let u := x/(N:ℝ)
  have he : (exp (I*u))^N=exp (I*x) := by
    rw [← exp_nat_mul]; congr 1
    have hu : (N:ℂ)*(u:ℂ) = x := by
      exact_mod_cast (show (N:ℝ)*u=x by dsimp [u]; field_simp)
    linear_combination I*hu
  have h := diff_powers (step u) (exp (I*u)) (Real.exp |u|)
    (Real.one_le_exp (abs_nonneg _)) (step_norm u)
    (by simp [Complex.norm_exp]) N
  rw [he] at h
  have eu : (Real.exp |u|)^N = Real.exp |x| := by
    rw [← Real.exp_nat_mul]; congr 1
    dsimp [u]; rw [abs_div,abs_of_pos hp]; field_simp
  rw [eu] at h
  apply h.trans
  have ux : |u| ≤ |x| := by dsimp [u]; rw [abs_div,abs_of_pos hp]; exact div_le_self (abs_nonneg _) hN
  have h' := mul_le_mul_of_nonneg_left (step_diff u) (mul_nonneg hp.le (Real.exp_pos |x|).le)
  apply h'.trans
  have xx : |x|^2 ≤ Real.exp (2*|x|) := by
    rw [two_mul,Real.exp_add,pow_two]
    have hx := (by linarith [Real.add_one_le_exp |x|] : |x| ≤ Real.exp |x|)
    exact mul_self_le_mul_self (abs_nonneg _) hx
  have E := mul_le_mul xx (Real.exp_le_exp.mpr ux) (Real.exp_pos _).le (Real.exp_pos _).le
  have M := mul_le_mul_of_nonneg_left E (show 0 ≤ (2/(N:ℝ))*Real.exp |x| by positivity)
  calc
    _ = (2/(N:ℝ))*Real.exp |x| * (|x|^2*Real.exp |u|) := by
      dsimp [u]; rw [abs_div,abs_of_pos hp]; field_simp; ring
    _ ≤ _ := M
    _ = _ := by change _ = (2/(N:ℝ))*_; rw [mul_assoc,← Real.exp_add,← Real.exp_add]; congr 2; ring

theorem laplacePoly_expansion (m : ℕ) (x : ℝ) :
    laplacePoly m x = ∑ j ∈ Finset.range (m+2),
      (((m+1).choose j : ℂ) * I^j*(1-I)^(m+1-j)) *
        (Real.exp ((j:ℝ)/((m+1:ℕ):ℝ)*x):ℂ) := by
  let u := x/((m+1:ℕ):ℝ)
  change (step u)^(m+1) = _
  rw [show step u = I*(Real.exp u:ℂ)+(1-I) by unfold step; ring,add_pow]
  apply Finset.sum_congr rfl
  intro j _
  have he : (Real.exp u:ℂ)^j = (Real.exp ((j:ℝ)/((m+1:ℕ):ℝ)*x):ℂ) := by
    rw [← ofReal_pow,← Real.exp_nat_mul]
    congr 2; dsimp [u]; ring
  rw [mul_pow,he]
  ring

end
end GameUniqueness.Curtiss
