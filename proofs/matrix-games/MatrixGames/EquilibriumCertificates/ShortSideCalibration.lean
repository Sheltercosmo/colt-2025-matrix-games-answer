import MatrixGames.EquilibriumCertificates.ThinStageRisk
import Mathlib.Data.Complex.ExponentialBounds

/-! # Calibration of sparse refreshes without a logarithm of the longer side -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
open MeasureTheory ProbabilityTheory Real Set ThinGames
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

def tuned (n m : ℕ) (b : ℝ) : Design where
  warmRepeats := ⌈32*b*log (2*m)⌉₊+1
  halfRounds := ⌈(n:ℝ)*(1+b)/m⌉₊

theorem warm_pos (n m : ℕ) (b : ℝ) : 0<(tuned n m b).warmRepeats := Nat.zero_lt_succ _

private theorem finite_geometric {q : ℝ} (qp : 0≤q) (lo : q<1) (N : ℕ) :
    ∑ j∈Finset.range N,q^j≤1/(1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr lo)).mpr
  linarith only [geom_sum_mul_neg q N,pow_nonneg qp N]

theorem tail_sum {r c : ℝ} (hr : 0<r) (hc : 0<c) (u T : ℕ) :
    (∑ l : Fin (T+1),if u≤l.val then tailRate c r l else 0) ≤
      tailRate c r u*ENNReal.ofReal (1+2*c/r^2) := by
  let t := r^2/(2*c)
  have tp : 0<t := by dsimp [t]; positivity
  let q := exp (-t)
  have q0 : 0≤q := (exp_pos _).le
  have q1 : q<1 := exp_lt_one_iff.mpr (by linarith)
  have ratio : 1/(1-q)≤1+1/t := by
    have rq : q≤1/(1+t) := by
      rw [show q=(exp t)⁻¹ from exp_neg t,←one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp t])
    have aux := (le_div_iff₀ (by linarith : 0<1+t)).mp rq
    apply (div_le_iff₀ (sub_pos.mpr q1)).mpr
    rw [show (1+1/t)*(1-q)=(t+1)*(1-q)/t by field_simp]
    exact (le_div_iff₀ tp).mpr (by nlinarith only [aux])
  have eq (l : ℕ) : tailRate c r l=ENNReal.ofReal (2*exp (-(l:ℝ)*t)) := by
    unfold tailRate; congr 2; dsimp [t]; ring
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => if u≤l then tailRate c r l else 0) (T+1)]
  by_cases h : T+1≤u
  · have zz : ∀ j∈Finset.range (T+1),¬u≤j := by intro j hj; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_zero (fun j hj => if_neg (zz j hj))]; exact zero_le _
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [hs,Finset.sum_range_add]
    have zz : ∀ j∈Finset.range u,¬u≤j := fun j hj => Nat.not_le.mpr (Finset.mem_range.mp hj)
    rw [Finset.sum_eq_zero (s:=Finset.range u) (fun j hj => if_neg (zz j hj)),zero_add]
    simp only [Nat.le_add_right,if_true]
    have fact (j : ℕ) : tailRate c r (u+j)=ENNReal.ofReal (2*exp (-(u:ℝ)*t)*q^j) := by
      rw [eq,←exp_nat_mul]; congr 1; push_cast
      rw [mul_assoc,←exp_add]; congr 2; ring
    simp_rw [fact]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity : ∀ j∈Finset.range s,0≤2*exp (-(u:ℝ)*t)*q^j),
      ←Finset.mul_sum,eq,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (finite_geometric q0 q1 s).trans (ratio.trans_eq ?_)
    dsimp [t]; field_simp

theorem tuned_tail {m : ℕ} [NeZero m] (n : ℕ) {r c : ℝ} (hr : 0<r) (hc : 0<c) :
    tailRate c r (tuned n m (c/r^2)).warmRepeats ≤ ENNReal.ofReal (1/(1000*(m:ℝ)^3)) := by
  let D := tuned n m (c/r^2)
  have mm : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
  have mp : 0<(m:ℝ) := by linarith
  have lo : 32*(c/r^2)*log (2*m)≤D.warmRepeats := by
    refine (Nat.le_ceil _).trans ?_; dsimp [D,tuned]; push_cast; linarith
  have expbd : -(D.warmRepeats:ℝ)*r^2/(2*c) ≤ -(16*log (2*m)) := by
    apply (div_le_iff₀ (by positivity : 0<2*c)).mpr
    have p := mul_le_mul_of_nonneg_right lo (sq_nonneg r)
    field_simp at p
    nlinarith only [p]
  have power : exp (-(16*log (2*m)))=1/(2*(m:ℝ))^16 := by
    rw [exp_neg,←one_div,show (16:ℝ)*log (2*m)=((16:ℕ):ℝ)*log (2*m) by norm_num,
      exp_nat_mul,exp_log (by positivity)]
  have bd : 2000*(m:ℝ)^3 ≤ (2*(m:ℝ))^16 := by
    rw [mul_pow]; norm_num
    have p := pow_le_pow_right₀ mm (show 3≤16 by decide)
    nlinarith only [p,pow_nonneg mp.le 3]
  apply ENNReal.ofReal_le_ofReal
  calc
    2*exp (-(D.warmRepeats:ℝ)*r^2/(2*c)) ≤ 2*exp (-(16*log (2*m))) := by gcongr
    _ = 2/(2*(m:ℝ))^16 := by rw [power]; ring
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [bd])

theorem tuned_horizon {n m : ℕ} [NeZero m] (mn : m≤n) {b : ℝ} (bp : 0<b) :
    (horizon (tuned n m b) n m:ℝ) ≤ 128*(n:ℝ)*m^2*(1+b*log (2*m)) := by
  let D := tuned n m b
  have mm : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
  have mp : 0<(m:ℝ) := by linarith
  have le : (m:ℝ)≤n := by exact_mod_cast mn
  have np : 0<(n:ℝ) := by linarith
  have lg : (1/2:ℝ)≤log (2*m) := by
    have a : exp (1/2) ≤ 2 := by
      have h : exp (1/2)^2=exp (1:ℝ) := by rw [sq,←exp_add]; norm_num
      nlinarith only [h,exp_one_lt_d9,exp_pos (1/2)]
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have wu : (D.warmRepeats:ℝ)≤32*b*log (2*m)+2 := by
    have hh := Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0≤32*b) (by linarith : 0≤log (2*m)))
    dsimp [D,tuned]; push_cast; linarith
  have tu : (trials D:ℝ)≤2*((n:ℝ)*(1+b)/m)+3 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0≤(n:ℝ)*(1+b)/m)
    dsimp [trials,D,tuned]; push_cast; linarith
  have id : horizon D n m=m*(n*m*D.warmRepeats+trials D*(m*m)) := by
    simp [horizon,duration,warm,sweepLength_eq,width]
  rw [id]; push_cast
  have pw := mul_le_mul_of_nonneg_left wu (show 0≤(n:ℝ)*m^2 by positivity)
  have pt := mul_le_mul_of_nonneg_left tu (show 0≤(m:ℝ)^3 by positivity)
  have prod : (m:ℝ)^3*(2*((n:ℝ)*(1+b)/m)+3)=2*n*m^2*(1+b)+3*m^3 := by field_simp; ring
  rw [prod] at pt
  simp only [trials,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at pt
  have sm := mul_le_mul_of_nonneg_right le (sq_nonneg (m:ℝ))
  have lb := mul_le_mul_of_nonneg_left lg (show 0≤(n:ℝ)*m^2*b by positivity)
  nlinarith only [pw,pt,sm,lb,mul_nonneg (show 0≤(n:ℝ)*m^2*b by positivity) (show 0≤log (2*m) by linarith),
    (show 0≤(n:ℝ)*m^2 by positivity)]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
