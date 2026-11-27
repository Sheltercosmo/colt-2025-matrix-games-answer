import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Rational certificates for the exponential at rational inputs

Range reduction puts the argument in the unit interval in absolute value.
A rational Taylor polynomial gives two endpoints there. Integer powering
restores the original argument. Every operation in the evaluator uses
integer or rational arithmetic.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalExponential
open Finset Real
open scoped BigOperators

def polynomial (n : ℕ) (x : ℚ) := ∑ j∈range n,x^j/(j.factorial:ℚ)
def steps (x : ℚ) := max 1 ⌈|x|⌉₊
def terms (d : ℕ) (e : ℚ) := max 1 ⌈(4*d*4^d:ℚ)/e⌉₊

def enclosure (x e : ℚ) : ℚ×ℚ :=
  let d := steps x
  let n := terms d e
  let b := polynomial n (x/d)
  let r := 2/(n:ℚ)
  ((max 0 (b-r))^d, (min 4 (b+r))^d)

private theorem taylor {x : ℚ} {n : ℕ} (hn : 0<n) (hx : |(x:ℝ)|≤1) :
    |exp (x:ℝ)-(polynomial n x:ℝ)|≤2/(n:ℝ) := by
  have e := Real.exp_bound (n:=n) hx hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have fact : (1:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_pos n
  have b : |(x:ℝ)|^n≤1 := pow_le_one₀ (abs_nonneg _) hx
  have nf : (n:ℝ)≤n.factorial := by exact_mod_cast Nat.self_le_factorial n
  have nn : (1:ℝ)≤n := by exact_mod_cast hn
  have r : |(x:ℝ)|^n*((n+1:ℕ):ℝ)/((n.factorial:ℝ)*n)≤2/n := by
    apply (div_le_div_iff₀ (by positivity) np).mpr
    push_cast
    have hi := mul_le_mul_of_nonneg_right b (show 0≤(n:ℝ)+1 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hi np.le,
      mul_le_mul_of_nonneg_right nf np.le,mul_le_mul_of_nonneg_right nn np.le]
  apply le_trans _ r
  dsimp [polynomial]
  push_cast
  simp only [Nat.cast_succ] at e
  convert e using 1 <;> ring

private theorem le_power_spread {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤4) (d : ℕ) :
    b^d-a^d≤d*4^d*(b-a) := by
  have gap : 0≤b-a := sub_nonneg.mpr hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ,pow_succ,Nat.cast_succ]
    have x := mul_le_mul_of_nonneg_right ih (ha.trans hab)
    have y := mul_le_mul_of_nonneg_left hb (show 0≤(d:ℝ)*4^d*(b-a) by positivity)
    have aa : a^d≤(4:ℝ)^d := pow_le_pow_left₀ ha (hab.trans hb) d
    have z := mul_le_mul_of_nonneg_right aa (sub_nonneg.mpr hab)
    nlinarith only [x,y,z,show 0≤(4:ℝ)^d*(b-a) by positivity]

/-- Both endpoints and their width are certified in the real numbers. -/
theorem enclosure_correct (x : ℚ) {e : ℚ} (he : 0<e) :
    ((enclosure x e).1:ℝ)≤exp (x:ℝ) ∧ exp (x:ℝ)≤((enclosure x e).2:ℝ) ∧
      (enclosure x e).2-(enclosure x e).1≤e := by
  let d := steps x
  let n := terms d e
  have dp : 0<d := (by norm_num : 0<1).trans_le (le_max_left ..)
  have np : 0<n := (by norm_num : 0<1).trans_le (le_max_left ..)
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have yp : |x|≤(d:ℚ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈|x|⌉₊)
  have sy : |((x/(d:ℚ):ℚ):ℝ)|≤1 := by
    exact_mod_cast (show |x/(d:ℚ)|≤1 by rw [abs_div,abs_of_pos (by exact_mod_cast dp : (0:ℚ)<d),div_le_one (by positivity)]; exact yp)
  let v := polynomial n (x/d)
  let lo := max 0 (v-2/(n:ℚ))
  let hi := min 4 (v+2/(n:ℚ))
  have h := abs_le.mp (taylor np sy)
  have loReal : (lo:ℝ)≤exp ((x/(d:ℚ):ℚ):ℝ) := by
    dsimp only [lo,v]; push_cast
    push_cast at h
    exact max_le (exp_pos _).le (by linarith [h.1])
  have hiReal : exp ((x/(d:ℚ):ℚ):ℝ)≤(hi:ℝ) := by
    dsimp only [hi,v]; push_cast
    push_cast at h
    apply le_min
    · exact (exp_le_exp.mpr ((le_abs_self _).trans (by simpa using sy))).trans (by linarith [exp_one_lt_d9])
    · linarith
  have lob : (0:ℝ)≤lo := by exact_mod_cast le_max_left 0 (v-2/(n:ℚ))
  have hib : (hi:ℝ)≤4 := by exact_mod_cast min_le_left (4:ℚ) (v+2/n)
  have ex : exp ((x/(d:ℚ):ℚ):ℝ)^d=exp (x:ℝ) := by
    rw [←exp_nat_mul]; push_cast; field_simp
  have wide : (hi:ℝ)-(lo:ℝ)≤4/n := by
    have l : v-2/(n:ℚ)≤lo := le_max_right .. 
    have u : hi≤v+2/(n:ℚ) := min_le_right ..
    have lr : (((v-2/(n:ℚ)):ℚ):ℝ)≤(lo:ℝ) := Rat.cast_le.mpr l
    have ur : (hi:ℝ)≤(((v+2/(n:ℚ)):ℚ):ℝ) := Rat.cast_le.mpr u
    push_cast at lr ur
    rw [show (4:ℝ)/n=2/n+2/n by ring]; linarith
  have nt : (4*(d:ℚ)*4^d)/e≤n := (Nat.le_ceil _).trans (by dsimp [n,terms]; exact_mod_cast le_max_right 1 ⌈(4*(d:ℚ)*4^d)/e⌉₊)
  have cb := (div_le_iff₀ he).mp nt
  have cb' : 4*(d:ℝ)*4^d≤(n:ℝ)*(e:ℝ) := by exact_mod_cast cb
  have wid := le_power_spread lob (loReal.trans hiReal) hib d
  have w := mul_le_mul_of_nonneg_left wide (show 0≤(d:ℝ)*4^d by positivity)
  have we : (d:ℝ)*4^d*(4/n)≤(e:ℝ) := by rw [←mul_div_assoc,div_le_iff₀ nr]; nlinarith only [cb']
  refine ⟨?_,?_,?_⟩
  · change ((lo^d:ℚ):ℝ)≤_
    rw [Rat.cast_pow,←ex]
    exact pow_le_pow_left₀ lob loReal d
  · change _≤((hi^d:ℚ):ℝ)
    rw [Rat.cast_pow,←ex]
    exact pow_le_pow_left₀ (exp_pos _).le hiReal d
  · change hi^d-lo^d≤e
    exact_mod_cast wid.trans (w.trans we)

end GameUniqueness.EquilibriumCertificates.RationalExponential
