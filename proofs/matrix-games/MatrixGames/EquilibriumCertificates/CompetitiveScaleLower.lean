import MatrixGames.EquilibriumCertificates.ScaleWindowPacking

/-! # The price of an unknown payoff scale in two-by-two games -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set BlockContrast
open scoped ENNReal NNReal BigOperators
noncomputable section

/-- Scaling the payoffs, error tolerance, and noise proxy together preserves
the competitive experiment. -/
theorem competitive_scale_le (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) {k : ℝ} (hk : 0<k) :
    competitive n m c ε δ ≤ competitive n m (sqNN k*c) (k*ε) δ := by
  apply le_iInf; intro P
  apply (competitive_le (scaled_correct hk P.property)).trans
  apply iSup_le; intro A
  have cost : (⨆ E : CellLaws A c,expected (scaledRule k P.1) E) ≤
      ⨆ F : CellLaws (scaleBoard k A) (sqNN k*c),expected P.1 F := by
    apply iSup_le; intro E; rw [scaled_expected]; exact le_iSup _ (scaledCells k E)
  have ratio := named_ratio_le P.1 (scaleBoard k A) (sqNN k*c) (k*ε) δ
  rw [pointwise_scale A c ε δ hk] at ratio
  exact (ENNReal.div_le_div_right cost _).trans ratio

theorem competitive_scale (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) {k : ℝ} (hk : 0<k) :
    competitive n m (sqNN k*c) (k*ε) δ = competitive n m c ε δ := by
  have inv := competitive_scale_le n m (sqNN k*c) (k*ε) δ (inv_pos.mpr hk)
  have nois : sqNN k⁻¹*(sqNN k*c) = c := by ext; simp [sqNN,inv_pow,←mul_assoc,hk.ne']
  rw [nois,←mul_assoc,inv_mul_cancel₀ hk.ne',one_mul] at inv
  exact le_antisymm inv (competitive_scale_le n m c ε δ hk)

set_option maxHeartbeats 800000 in
private theorem packing_implies_loglog {ε δ R : ℝ} (he : 0<ε) (hd : 0<δ) (small : δ≤1/10)
    (r1 : 1≤R) {P : Rule 2 2} (correct : globallyCorrect P 1 ε δ) (ratio : ruleRatio P 1 ε δ≤ENNReal.ofReal R) :
    log (2+log (2+1/ε^2)) ≤ 3000000000*(R*log (1/δ)) := by
  let b := 1/ε^2
  have bp : 0<b := by dsimp [b]; positivity
  let L := log (1/δ)
  have oneL : 1≤L := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    exact (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ)≤3)).trans ((le_div_iff₀ hd).mpr (by linarith))
  let G := 1000000000*(R*L)
  have gBig : 100≤G := by dsimp [G]; nlinarith [mul_le_mul r1 oneL zero_le_one (by linarith)]
  have gp : 0<G := by linarith
  have ep := exp_pos G
  have main : log (b/16) ≤ G*exp G := by
    by_cases smallb : b≤16
    · exact (log_nonpos (by positivity) ((div_le_one (by norm_num)).mpr smallb)).trans (mul_nonneg gp.le ep.le)
    have big : 1≤b/16 := (one_le_div (by norm_num)).mpr (le_of_not_ge smallb)
    let H := log (b/16)/G
    have hp : 0≤H := div_nonneg (log_nonneg big) gp.le
    let N := ⌊H⌋₊+1
    have cap := scale_window_packing he hd small r1 correct ratio N (fun j => by
      have lim : (j:ℕ)≤⌊H⌋₊ := by have := j.isLt; change (j:ℕ)<⌊H⌋₊+1 at this; omega
      have lim' : (j:ℝ)≤H := (Nat.cast_le.mpr lim).trans (Nat.floor_le hp)
      have m := (le_div_iff₀ gp).mp lim'
      have expb : exp ((j:ℕ)*G) ≤ b/16 := (exp_le_exp.mpr m).trans_eq (exp_log (by positivity))
      have result := mul_le_mul_of_nonneg_left expb (by positivity : 0≤16*ε^2)
      have id : 16*ε^2*(b/16)=1 := by dsimp [b]; field_simp [he.ne']; ring
      exact result.trans_eq id)
    have nn : H < (N:ℝ) := by simpa only [N,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one H
    have r := (div_le_iff₀ gp).mp (nn.le.trans cap)
    linarith only [r]
  have upper : log (2+b) ≤ 18+G*exp G := by
    by_cases sb : b≤1
    · exact (log_le_sub_one_of_pos (by positivity : 0<2+b)).trans (by nlinarith [mul_nonneg gp.le ep.le])
    have eq : 3*b = 48*(b/16) := by ring
    have h := log_le_log (by positivity : 0<2+b) (by linarith [le_of_not_ge sb] : 2+b≤3*b)
    rw [eq,log_mul (by norm_num) (by positivity)] at h
    have num : log 48 ≤ 18 := by
      apply le_trans _ (show (6:ℝ)≤18 by norm_num)
      apply log_le_iff_le_exp (by norm_num) |>.mpr
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (show (2:ℝ)≤exp 1 by linarith [add_one_le_exp (1:ℝ)]) 6
      rw [←exp_nat_mul] at this; norm_num at this; linarith
    linarith
  have eg := add_one_le_exp G
  have gg : G≤exp G := by linarith
  have eg2 : 2≤exp G := by linarith
  have eg20 : 20≤exp G := by linarith
  have sq : 1≤ exp G := by linarith
  have cube : 2+log (2+b) ≤ exp (3*G) := by
    rw [show 3*G=G+G+G by ring,exp_add,exp_add]
    calc
      _ ≤ 20+G*exp G := by linarith
      _ ≤ exp G+exp G*exp G := add_le_add eg20 (mul_le_mul_of_nonneg_right gg ep.le)
      _ ≤ 2*(exp G*exp G) := by nlinarith [mul_le_mul_of_nonneg_right sq ep.le]
      _ ≤ exp G*exp G*exp G := by nlinarith only [mul_le_mul_of_nonneg_right eg2 (mul_nonneg ep.le ep.le)]
  have pos : 0<2+log (2+b) := by have := log_nonneg (show 1≤2+b by linarith); linarith
  have endp := (log_le_iff_le_exp pos).mpr cube
  change log (2+log (2+b)) ≤ _
  convert endp using 1; dsimp [G,L]; ring

/-- A single globally correct procedure pays an iterated-logarithmic
adaptation penalty somewhere among two-by-two real payoff matrices. -/
theorem competitive_scale_lower {c : ℝ≥0} {ε δ : ℝ} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    ENNReal.ofReal ((1+log (2+log (2+(c:ℝ)/ε^2))/log (1/δ))/3000000001) ≤ competitive 2 2 c ε δ := by
  have hp : 0<sqrt (c:ℝ) := sqrt_pos.mpr (by exact_mod_cast hc)
  have noise : sqNN (sqrt (c:ℝ))*1=c := by ext; simp [sqNN,Real.sq_sqrt c.coe_nonneg]
  let e := ε/sqrt (c:ℝ)
  have pep : 0<e := div_pos he hp
  have sc : sqrt (c:ℝ)*e=ε := by dsimp [e]; field_simp
  have id : 1/e^2=(c:ℝ)/ε^2 := by dsimp [e]; rw [div_pow,Real.sq_sqrt c.coe_nonneg]; field_simp
  have eq := competitive_scale 2 2 1 e δ hp
  rw [noise,sc] at eq
  rw [eq,←id]
  apply le_iInf; intro Q
  let X := ruleRatio Q.val 1 e δ
  by_cases inf : X=∞
  · change _≤X; rw [inf]; exact le_top
  let R := X.toReal
  have exactR : ENNReal.ofReal R=X := ENNReal.ofReal_toReal inf
  have r1 : 1≤R := by
    have low := unit_scale_ratio_one pep hd small Q.property
    have := ENNReal.toReal_mono inf low
    simpa only [ENNReal.toReal_one] using this
  have logpos : 0<log (1/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have m := packing_implies_loglog pep hd small r1 Q.property exactR.ge
  change _≤X; rw [←exactR]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3000000001)).mpr
  have b : log (2+log (2+1/e^2))/log (1/δ)≤3000000000*R :=
    (div_le_iff₀ logpos).mpr (by linarith only [m])
  linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

