import MatrixGames.EquilibriumCertificates.TrimmedReportRisk
import MatrixGames.EquilibriumCertificates.GaussianAugmentation
import MatrixGames.EquilibriumCertificates.EvidenceExceptionalSet
import Mathlib.Data.Complex.ExponentialBounds

/-! # Universal constants for Gaussian extraction

All numerical choices below are independent of the matrix, both dimensions,
the accuracy, and the confidence level. The large values allow direct bounds
for rounded sample counts throughout the full confidence range. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MatrixGames.EquilibriumCertificates Augmentation Real
noncomputable section

def extractionDenom : ℝ := 201000000000
def augmentationFactor : ℝ := 256*extractionDenom
def horizonFactor : ℝ := augmentationFactor+205
def priorFactor : ℝ := extractionDenom+1000*horizonFactor/evidenceSlope
def massFactor : ℝ := extractionDenom+250000500*horizonFactor+100*priorFactor/shiftIntervalConstant

theorem extractionDenom_pos : 0<extractionDenom := by norm_num [extractionDenom]
theorem augmentationFactor_pos : 0<augmentationFactor := by norm_num [augmentationFactor,extractionDenom]
theorem horizonFactor_pos : 0<horizonFactor := by norm_num [horizonFactor,augmentationFactor,extractionDenom]
theorem priorFactor_pos : 0<priorFactor := by
  have := evidenceSlope_pos
  have := horizonFactor_pos
  have := extractionDenom_pos
  unfold priorFactor
  positivity
theorem massFactor_pos : 0<massFactor := by
  have := extractionDenom_pos
  have := horizonFactor_pos
  have := priorFactor_pos
  have := shiftIntervalConstant_pos
  unfold massFactor
  positivity

theorem extraction_confidence_scale {δ : ℝ} (hδ : 0<δ) (small : δ≤1/10) : 1≤log (1/δ) := by
  rw [le_log_iff_exp_le (by positivity)]
  apply (le_div_iff₀ hδ).mpr
  have lt : exp 1<3 := exp_one_lt_d9.trans (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right lt.le hδ.le]

theorem extraction_radius_square {T δ : ℝ} (hT : 0<T) (hδ : 0<δ) (small : δ≤1/10) :
    (extractionScale T δ/100)^2= log (1/δ)/(extractionDenom*T) := by
  have lp : 0<log (1/δ) := zero_lt_one.trans_le (extraction_confidence_scale hδ small)
  unfold extractionScale extractionDenom
  rw [div_pow,Real.sq_sqrt (by positivity)]
  ring

private theorem baseline_log {δ : ℝ} (hδ : 0<δ) (small : δ≤1/10) :
    log (2000/δ^3) ≤ 7*log (1/δ) := by
  have h10 : (10:ℝ)≤1/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hh : log 2000 ≤ 4*log (1/δ) := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) h10 4
    rw [← Nat.cast_ofNat (n:=4), ← Real.log_pow]
    apply Real.log_le_log (by norm_num)
    exact (by norm_num : (2000:ℝ)≤10^4).trans h4
  rw [Real.log_div (by norm_num) (pow_ne_zero _ hδ.ne'),Real.log_pow]
  rw [Real.log_div one_ne_zero hδ.ne',Real.log_one,zero_sub] at hh ⊢
  norm_num at hh ⊢
  linarith

theorem calibrated_horizon {T : ℝ} (hT : 1≤T) (n : ℕ) (hn : (n:ℝ)≤5*T/4) :
    ((⌈200*T⌉₊+capacity (augmentationFactor*T) n:ℕ):ℝ) ≤ horizonFactor*T := by
  have Tpos : 0≤T := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0≤200*T by positivity)
  have bpos := augmentationFactor_pos
  have h2 := Nat.ceil_lt_add_one (show 0≤augmentationFactor*T by positivity)
  unfold capacity horizonFactor
  push_cast
  linarith

private theorem saturation {x k : ℝ} (px : 0≤x) (bx : x≤1) (hk : 100*x≤k) :
    (99/100)*x ≤ 1-exp (-k) := by
  have p : 0<1+100*x := by positivity
  have ex : 1+100*x ≤ exp k := by linarith [add_one_le_exp k]
  have lower : (exp k)⁻¹ ≤ 1/(1+100*x) := by
    rw [one_div]
    exact inv_anti₀ p ex
  rw [exp_neg]
  have num : 1/(1+100*x) ≤ 1-99/100*x := by
    apply (div_le_iff₀ p).mpr
    nlinarith [mul_nonneg px (sub_nonneg.mpr bx)]
  linarith

theorem extraction_calibration {T δ : ℝ} (hT : 1≤T) (hδ : 0<δ) (small : δ≤1/10)
    (n : ℕ) (hn : (n:ℝ)≤5*T/4) :
    let L := log (1/δ)
    let r := extractionScale T δ/100
    let s := augmentationFactor*T
    let t := ((⌈200*T⌉₊+capacity s n : ℕ) : ℝ)
    let h := priorFactor*T/L
    let b := massFactor*T/L
    log (2000/δ^3) ≤ r^2*s/32 ∧ t≤horizonFactor*T ∧ 1≤h*r^2 ∧
      7*t/h/(evidenceSlope*L)≤9/1000 ∧
      (99/100)*exp (-L/20) ≤ posteriorRiskFloor h L b t (1000*t) r := by
  dsimp only
  let L := log (1/δ)
  let r := extractionScale T δ/100
  let t : ℝ := (⌈200*T⌉₊+capacity (augmentationFactor*T) n : ℕ)
  let h := priorFactor*T/L
  have lp : 1≤L := extraction_confidence_scale hδ small
  have Lp : 0<L := zero_lt_one.trans_le lp
  have Tp : 0<T := zero_lt_one.trans_le hT
  have dp := extractionDenom_pos
  have cp := priorFactor_pos
  have kp := horizonFactor_pos
  have ep := evidenceSlope_pos
  have ip := shiftIntervalConstant_pos
  have hp : 0<h := by dsimp [h]; positivity
  have sq : r^2=L/(extractionDenom*T) := extraction_radius_square Tp hδ small
  have ht : t≤horizonFactor*T := calibrated_horizon hT n hn
  change _ ≤ r^2*(augmentationFactor*T)/32 ∧ t≤horizonFactor*T ∧ 1≤h*r^2 ∧
    7*t/h/(evidenceSlope*L)≤9/1000 ∧
    99/100*exp (-L/20) ≤ posteriorRiskFloor h L (massFactor*T/L) t (1000*t) r
  refine ⟨?_,ht,?_,?_,?_⟩
  · rw [sq,augmentationFactor]
    have eq : L/(extractionDenom*T)*(256*extractionDenom*T)/32=8*L := by field_simp; ring
    rw [eq]
    linarith [baseline_log hδ small]
  · rw [sq]
    have eq : h*(L/(extractionDenom*T)) = priorFactor/extractionDenom := by
      dsimp [h]
      field_simp
      ring
    rw [eq]
    apply (le_div_iff₀ dp).mpr
    unfold priorFactor
    have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1000) kp.le) ep.le
    linarith
  · have ec : 1000*horizonFactor ≤ priorFactor*evidenceSlope := by
      unfold priorFactor
      field_simp
      nlinarith [mul_nonneg dp.le ep.le]
    have q : (9/1000:ℝ)*(evidenceSlope*L)*h = 9/1000*(priorFactor*evidenceSlope)*T := by
      dsimp [h]
      field_simp
      ring
    apply (div_le_iff₀ (mul_pos ep Lp)).mpr
    apply (div_le_iff₀ hp).mpr
    rw [q]
    nlinarith [mul_le_mul_of_nonneg_right ec Tp.le,mul_nonneg kp.le Tp.le]
  · have invr : 1/r^2=extractionDenom*T/L := by rw [sq]; field_simp
    have nc : t/(L/500) ≤ 500*horizonFactor*T/L := by
      rw [div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ Lp.le
      linarith
    have zc : 1000*t/(L/500)^2 ≤ 250000000*horizonFactor*T/L := by
      apply (div_le_iff₀ (sq_pos_of_pos (div_pos Lp (by norm_num)))).mpr
      have eq : 250000000*horizonFactor*T/L*(L/500)^2=1000*(horizonFactor*T)*L := by field_simp; ring
      rw [eq]
      nlinarith [mul_nonneg (mul_nonneg kp.le Tp.le) (sub_nonneg.mpr lp)]
    have remaining : 100*h/shiftIntervalConstant ≤ retainedMass (massFactor*T/L) t (1000*t) r L := by
      unfold retainedMass
      rw [invr]
      have alg : massFactor*T/L = extractionDenom*T/L + 500*horizonFactor*T/L +
        250000000*horizonFactor*T/L + 100*h/shiftIntervalConstant := by
        dsimp [massFactor,h]; ring
      rw [alg]
      linarith
    let x := exp (-L/20)
    have xp : 0<x := exp_pos _
    have xu : x≤1 := exp_le_one_iff.mpr (by linarith)
    apply saturation xp.le xu
    have h1 := mul_le_mul_of_nonneg_left remaining (show 0≤x*shiftIntervalConstant/h by positivity)
    have he : x*shiftIntervalConstant/h*(100*h/shiftIntervalConstant) = 100*x := by field_simp; ring
    rw [he] at h1
    exact h1

theorem extraction_risk_contradiction {δ : ℝ} (hδ : 0<δ) (small : δ≤1/10) :
    δ+(1/1000)*δ^3 < (22/100)*(99/100)*exp (-(7/100)*log (1/δ)) := by
  let L := log (1/δ)
  have one : 1≤L := extraction_confidence_scale hδ small
  have e : exp L=1/δ := exp_log (by positivity)
  have hi : 10 ≤ exp L := e ▸ (le_div_iff₀ hδ).mpr (by linarith)
  have hinv : exp (-L)=δ := by rw [exp_neg,e]; simp
  have five : 5≤exp (3*L/4) := by
    by_contra! lt
    have smallpow := pow_le_pow_left₀ (exp_nonneg _) lt.le 4
    rw [←Real.exp_nat_mul] at smallpow
    push_cast at smallpow
    rw [show (4:ℝ)*(3*L/4)=3*L by ring] at smallpow
    have bigpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) hi 3
    rw [←Real.exp_nat_mul] at bigpow
    norm_num at smallpow bigpow
    linarith
  have low : 5*δ≤exp (-(7/100)*L) := by
    have bound := mul_le_mul_of_nonneg_right five hδ.le
    rw [← hinv,←exp_add,show 3*L/4+-L= -L/4 by ring] at bound
    rw [hinv] at bound
    exact bound.trans (exp_le_exp.mpr (by linarith))
  have cube : δ^3≤δ := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr (show δ^2≤1 by
      nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0≤δ+1/10 by linarith)]))]
  change _ < 22/100*(99/100)*exp (-(7/100)*L)
  linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
