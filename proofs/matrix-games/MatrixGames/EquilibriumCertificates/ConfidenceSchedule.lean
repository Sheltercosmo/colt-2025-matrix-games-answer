import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! # Confidence calibration for a sequence of doubling experiments

With a terminal sample size that is a power of two, the confidence penalty
pays for the logarithm of the number of stages. The resulting dependence on
the noise-to-accuracy ratio is an iterated logarithm. -/
namespace GameUniqueness.EquilibriumCertificates.ConfidenceSchedule
open Real
noncomputable section

private def base (b L : ℝ) := 256*(1+b)*(1+L)
def stages (b L : ℝ) := ⌈8*log (base b L)⌉₊
def penalty (b L : ℝ) := L + log (8*((stages b L : ℝ)+1))

private theorem base_bounds {b L : ℝ} (hb : 0≤b) (hL : 1≤L) :
    256 ≤ base b L ∧ b ≤ base b L ∧ L ≤ base b L := by
  unfold base
  have prod := mul_nonneg hb (show 0≤L by linarith)
  constructor <;> first | constructor <;> nlinarith | nlinarith

theorem one_le_penalty (b : ℝ) {L : ℝ} (hL : 1≤L) : 1≤penalty b L := by
  dsimp only [penalty]
  have hh : 1≤8*((stages b L : ℝ)+1) := by have := Nat.cast_nonneg (α:=ℝ) (stages b L); linarith
  linarith [log_nonneg hh]

theorem terminal_size {b L : ℝ} (hb : 0≤b) (hL : 1≤L) :
    128*b*penalty b L ≤ (2:ℝ)^(stages b L) := by
  let T := base b L
  obtain ⟨lo,bt,lt'⟩ := base_bounds hb hL
  have positive : 0<T := by dsimp [T]; linarith
  have tl : 0≤log T := log_nonneg (by dsimp [T]; linarith)
  have jlo : 8*log T≤(stages b L:ℝ) := Nat.le_ceil _
  have jhi : (stages b L:ℝ)<8*log T+1 := Nat.ceil_lt_add_one (by positivity)
  have lng := log_le_sub_one_of_pos (show 0<8*((stages b L:ℝ)+1) by positivity)
  have ph : penalty b L ≤ 100*T := by
    dsimp only [penalty]
    change L≤T at lt'
    have tt : 256≤T := lo
    linarith [log_le_sub_one_of_pos positive]
  have large : (12800:ℝ)≤T^2 := by
    have tt : 256≤T := lo
    nlinarith [sq_nonneg (T-256)]
  calc
    128*b*penalty b L ≤ (128*T)*(100*T) :=
      mul_le_mul (by linarith [show b≤T from bt]) ph (by linarith [one_le_penalty b hL]) (by positivity)
    _ = 12800*T^2 := by ring
    _ ≤ T^2*T^2 := mul_le_mul_of_nonneg_right large (sq_nonneg T)
    _ = exp ((4:ℕ)*log T) := by rw [exp_nat_mul,exp_log positive]; ring
    _ ≤ exp ((stages b L:ℝ)*log 2) := by
      apply exp_le_exp.mpr
      have h2 : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
      have prod := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (stages b L))
      norm_num at *
      linarith
    _ = _ := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]

theorem penalty_bound {b L : ℝ} (hb : 0≤b) (hL : 1≤L) :
    penalty b L ≤ 13*(L+log (2+log (2+b))) := by
  let y := log (2+b)
  have hy : 0≤y := log_nonneg (by linarith)
  have lb : 0≤log (base b L) := log_nonneg (by linarith [(base_bounds hb hL).1])
  have l256 : log (256:ℝ) ≤ 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num,log_pow]
    norm_num1
    linarith [log_two_lt_d9]
  have total : log (base b L) ≤ 8+y+L := by
    unfold base
    rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) (by positivity)]
    have small : log (1+b)≤y := log_le_log (by positivity) (by linarith)
    linarith [log_le_sub_one_of_pos (show 0<1+L by linarith)]
  have jhi : (stages b L:ℝ) < 8*log (base b L)+1 := Nat.ceil_lt_add_one (by positivity)
  have hh : 8*((stages b L:ℝ)+1) ≤ 512*(2+y)*(1+L) := by
    nlinarith [mul_nonneg hy (show 0≤L by linarith)]
  have hh' := log_le_log (show 0<8*((stages b L:ℝ)+1) by positivity) hh
  have step : log (512*(2+y)*(1+L)) = (9:ℝ)*log 2 + log (2+y) + log (1+L) := by
    rw [log_mul (show 512*(2+y)≠0 by positivity) (show 1+L≠0 by linarith),
      log_mul (show (512:ℝ)≠0 by norm_num) (show 2+y≠0 by linarith),
      show (512:ℝ) = 2^9 by norm_num,log_pow]
    norm_num
  rw [step] at hh'
  change L+log (8*((stages b L:ℝ)+1)) ≤ 13*(L+log (2+y))
  have lg : 0≤log (2+y) := log_nonneg (by linarith)
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (show 0<1+L by linarith)]

end
end GameUniqueness.EquilibriumCertificates.ConfidenceSchedule
