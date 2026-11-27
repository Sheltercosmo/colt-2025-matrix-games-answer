import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A uniform exponential tail for the rectangular Cover count, allowing
a fixed number of removed rows and any retained fraction strictly below one. -/
namespace GameUniqueness.RectangularSignTail
open Finset

private theorem weighted (p l : ℕ) (hl : l ≤ p+1) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
    (∑ k ∈ range l, (p.choose k:ℝ))*x^l ≤ (1+x)^p := by
  rw [sum_mul]
  calc
    _ ≤ ∑ k ∈ range l, x^k*(p.choose k:ℝ) := by
      apply sum_le_sum
      intro k hk
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le hx' (mem_range.mp hk).le) (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ range (p+1), x^k*(p.choose k:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun k _ _ => by positivity)
    _ = _ := by rw [add_comm 1 x,add_pow]; simp

theorem exponential (h : ℝ) (hh : 0 ≤ h) (h1 : h < 1) (M : ℕ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N m l : ℕ, 0<m → 0<l → N ≤ m+M → (l:ℝ) ≤ h*N →
      2*(∑ k ∈ range l, ((m+l-1).choose k:ℝ))/((2:ℝ)^m*2^l) ≤ C*Real.exp (-c*N) := by
  let δ := (1-h)/2
  let x := 1-δ
  let A := (1+x)/2
  let B := A/x
  have hδ : 0 < δ := half_pos (sub_pos.mpr h1)
  have hx : 0 < x := by dsimp [x,δ]; linarith
  have hx' : x ≤ 1 := by dsimp [x]; linarith
  have hxH : h < x := by dsimp [x,δ]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  let c := (δ/2)*(1-h/x)
  have hc : 0 < c := mul_pos (half_pos hδ) (sub_pos.mpr ((div_lt_one hx).mpr hxH))
  refine ⟨c,hc,Real.exp (δ/2*(M+1)),Real.exp_pos _,?_⟩
  intro N m l hm hl hM hl'
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have pp : r+1+l-1=r+l := by omega
  rw [pp]
  have hb := weighted (r+l) l (by omega) x hx hx'
  have powx : 0 < x^l := pow_pos hx _
  have rat : 2*(∑ k ∈ range l, ((r+l).choose k:ℝ))/((2:ℝ)^(r+1)*2^l) ≤
      A^r*B^l := by
    apply (div_le_iff₀ (by positivity)).2
    apply (le_of_mul_le_mul_right _ powx)
    dsimp [B,A]
    have eqn : ((1+x)/2)^r*(((1+x)/2)/x)^l*((2:ℝ)^(r+1)*2^l)*x^l = 2*(1+x)^(r+l) := by
      rw [pow_add,pow_succ]; simp only [div_pow]; field_simp; ring
    rw [eqn,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb zero_le_two
  have ea : A ≤ Real.exp (-δ/2) := (by dsimp [A,x]; linarith : A ≤ -δ/2+1).trans (Real.add_one_le_exp _)
  have eb : B ≤ Real.exp (δ/(2*x)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    change ((1+x)/2)/x ≤ δ/(2*x)+1
    rw [div_le_iff₀ hx]
    have heq : (δ/(2*x)+1)*x = δ/2+x := by field_simp; ring
    rw [heq]
    dsimp [x]; linarith
  apply rat.trans ((mul_le_mul (pow_le_pow_left₀ hA.le ea r)
    (pow_le_pow_left₀ (div_nonneg hA.le hx.le) eb l) (pow_nonneg (div_nonneg hA.le hx.le) l)
    (pow_nonneg (Real.exp_pos _).le r)).trans ?_)
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hr : (N:ℝ) ≤ (r:ℝ)+1+M := by exact_mod_cast hM
  have H := mul_le_mul_of_nonneg_left hr (half_pos hδ).le
  have K := mul_le_mul_of_nonneg_left hl' (div_nonneg hδ.le (mul_pos zero_lt_two hx).le)
  dsimp [c]
  have eqc : δ / 2 * (1 - h / x) = δ / 2 - (δ / (2*x))*h := by ring
  rw [eqc]
  nlinarith only [H,K]

end GameUniqueness.RectangularSignTail
