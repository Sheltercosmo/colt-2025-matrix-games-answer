import MatrixGames.EquilibriumCertificates.ShortSideAllConfidences
import MatrixGames.EquilibriumCertificates.CompetitiveMinimaxComparison
import MatrixGames.EquilibriumCertificates.AllConfidencePointwiseEnvelope
import MatrixGames.EquilibriumCertificates.TwoActionAdaptation

/-! # The price of discovering a good answer when success is rare -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open Real
open scoped ENNReal NNReal
noncomputable section

private theorem two_action_floor (A : Fin 2→Fin 2→ℝ) {c : ℝ≥0} {ε δ : ℝ} (hd : 0≤δ) :
    ENNReal.ofReal (1-δ)≤pointwise A c ε δ := by
  rw [ENNReal.ofReal_sub 1 hd,ENNReal.ofReal_one]
  simpa using pointwise_ge_paired_action_coverage A c ε δ

private theorem log_weak_bounds {δ : ℝ} (hd : 1/10<δ) (hd' : δ<1) :
    1-δ ≤ log (1/δ) ∧ log (1/δ) ≤ 10*(1-δ) := by
  have h : 0<δ := by linarith
  constructor
  · rw [one_div,log_inv]; linarith [log_le_sub_one_of_pos h]
  · have a := log_le_sub_one_of_pos (one_div_pos.mpr h)
    have b : 1/δ-1=(1-δ)/δ := by field_simp
    exact a.trans (b.le.trans ((div_le_iff₀ h).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hd'.le) (show 0≤δ-1/10 by linarith)])))

private theorem two_action_profile {c : ℝ≥0} {ε δ : ℝ} (hd : 0<δ) (hd' : δ<1) :
    allConfidenceBenchmark 2 2 c ε δ =
      ENNReal.ofReal (4*((1-δ)+(c:ℝ)/ε^2*log (1/δ))) := by
  have l : 0≤log (1/δ) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have a := (sub_pos.mpr hd').le
  rw [allConfidenceBenchmark,show 4*((1-δ)+(c:ℝ)/ε^2*log (1/δ)) =
    (1-δ)*4+log (1/δ)*((c:ℝ)*(2+2)/ε^2) by ring,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul a,ENNReal.ofReal_mul l]
  norm_num

/-- For small and moderate target success, the optimal competitive ratio
lies between constant multiples of (1+b)/(1+αb) and 1+b, respectively.
The constants are independent of every experimental parameter. -/
theorem two_action_rare_competition :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧ ∀ (c : ℝ≥0) (ε δ : ℝ), 0<c → 0<ε → 1/10<δ → δ<1 →
      let b := (c:ℝ)/ε^2
      let a := 1-δ
      ENNReal.ofReal (k*(1+b)/(1+a*b)) ≤ competitive 2 2 c ε δ ∧
        competitive 2 2 c ε δ ≤ ENNReal.ofReal (K*(1+b)) := by
  obtain ⟨C,hC,ceiling⟩ := all_confidence_pointwise_upper 2 2
  let k := 1/(10*discoveryLowerFactor*C)
  let K := 40*shortSideUpperFactor 2
  have Dp := discoveryLowerFactor_pos
  have Up := shortSideUpperFactor_pos 2 (by decide)
  have kp : 0<k := by dsimp [k]; positivity
  have Kp : 0<K := by dsimp [K]; positivity
  refine ⟨k,K,kp,Kp,?_⟩
  intro c ε δ hc he hδ hδ'
  have hd : 0<δ := by linarith
  let b := (c:ℝ)/ε^2
  let a := 1-δ
  let l := log (1/δ)
  have ap : 0<a := sub_pos.mpr hδ'
  have bp : 0≤b := by dsimp [b]; positivity
  obtain ⟨al,la⟩ := log_weak_bounds hδ hδ'
  change a≤l at al; change l≤10*a at la
  have lp : 0≤l := ap.le.trans al
  let U := 10*C*a*(1+a*b)
  have uPos : 0<U := by dsimp [U]; positivity
  have upper (A : Fin 2→Fin 2→ℝ) : pointwise A c ε δ ≤ ENNReal.ofReal U := by
    apply (ceiling A c ε δ hc he hd hδ').trans
    apply ENNReal.ofReal_le_ofReal
    have eq : confidenceProfile 2 2 c ε δ = a+b*a*l := by norm_num [confidenceProfile,a,b,l]
    rw [eq]
    dsimp [U]
    have coef := mul_le_mul_of_nonneg_left la (mul_nonneg bp ap.le)
    nlinarith only [mul_le_mul_of_nonneg_left coef hC.le,mul_nonneg hC.le ap.le]
  have floorPos (A : Fin 2→Fin 2→ℝ) : 0<pointwise A c ε δ :=
    (ENNReal.ofReal_pos.mpr ap).trans_le (two_action_floor A hd.le)
  have leR := minimax_le_pointwise_ceiling_mul_competitive uPos floorPos upper
  have geR := pointwise_floor_mul_competitive_le_minimax ap (fun A => two_action_floor A hd.le)
    (fun A => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper A))
  obtain ⟨low,high⟩ := two_column_minimax_all_confidences (n:=2) (m:=2) rfl hc he hd hδ'
  rw [two_action_profile hd hδ'] at low high
  change ENNReal.ofReal (k*(1+b)/(1+a*b)) ≤ _ ∧ _ ≤ ENNReal.ofReal (K*(1+b))
  constructor
  · let d := discoveryLowerFactor*U
    have dp : 0<d := mul_pos Dp uPos
    apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr dp).ne' ENNReal.ofReal_ne_top).mp
    calc ENNReal.ofReal d*ENNReal.ofReal (k*(1+b)/(1+a*b)) ≤ ENNReal.ofReal (4*(a+b*l)) := by
           rw [←ENNReal.ofReal_mul dp.le]
           apply ENNReal.ofReal_le_ofReal
           have eq : d*(k*(1+b)/(1+a*b))=a*(1+b) := by
             dsimp [d,U,k]; field_simp [Dp.ne',hC.ne',show 1+a*b≠0 by positivity]; ring
           rw [eq]; nlinarith only [mul_le_mul_of_nonneg_left al bp,ap.le,mul_nonneg bp lp]
         _ ≤ ENNReal.ofReal discoveryLowerFactor*minimax 2 2 c ε δ := low
         _ ≤ ENNReal.ofReal discoveryLowerFactor*(ENNReal.ofReal U*competitive 2 2 c ε δ) := mul_le_mul_left' leR _
         _ = _ := by rw [←mul_assoc,←ENNReal.ofReal_mul Dp.le]
  · apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr ap).ne' ENNReal.ofReal_ne_top).mp
    apply geR.trans (high.trans ?_)
    rw [←ENNReal.ofReal_mul Up.le,←ENNReal.ofReal_mul ap.le]
    apply ENNReal.ofReal_le_ofReal
    change shortSideUpperFactor 2*(4*(a+b*l))≤a*(K*(1+b))
    have coef := mul_le_mul_of_nonneg_left la bp
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left coef Up.le,mul_nonneg Up.le ap.le]

/-- When success probability times the noise-to-precision ratio is at most
one, the price of adapting to the unknown board is exactly of order 1+b,
uniformly even outside the rare-success range. -/
theorem two_action_competition_small_product :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧ ∀ (c : ℝ≥0) (ε δ : ℝ), 0<c → 0<ε → 0<δ → δ<1 →
      (1-δ)*((c:ℝ)/ε^2)≤1 →
      ENNReal.ofReal (k*(1+(c:ℝ)/ε^2)) ≤ competitive 2 2 c ε δ ∧
        competitive 2 2 c ε δ ≤ ENNReal.ofReal (K*(1+(c:ℝ)/ε^2)) := by
  obtain ⟨k,K,kp,Kp,weak⟩ := two_action_rare_competition
  let C := 905216*extractionConstant
  have cp : 0<C := by dsimp [C]; linarith [extractionConstant_pos]
  refine ⟨min (k/2) (1/3),max K (5*C),lt_min (by positivity) (by norm_num),Kp.trans_le (le_max_left ..),?_⟩
  intro c ε δ hc he hd hd' product
  let b := (c:ℝ)/ε^2
  let a := 1-δ
  have ap : 0<a := sub_pos.mpr hd'
  have bp : 0≤b := by dsimp [b]; positivity
  have bp' : 0≤1+b := by linarith
  change a*b≤1 at product
  change ENNReal.ofReal (min (k/2) (1/3)*(1+b)) ≤ _ ∧ _ ≤ ENNReal.ofReal (max K (5*C)*(1+b))
  by_cases small : δ≤1/10
  · have a2 : 1/2≤a := by dsimp [a]; linarith
    have half : (1/2:ℝ)*b≤1 := (mul_le_mul_of_nonneg_right a2 bp).trans product
    have b2 : b≤2 := by linarith only [half]
    have hi := (two_action_adaptation hc he hd small).2
    have lo := HiddenSearch.one_le_competitive (n:=2) (m:=2) (by decide) (by decide) hc he hd hd'
    have L : 1≤log (1/δ) := (le_of_lt (show 1<log 10 by rw [←exp_lt_exp,exp_log (by norm_num)]; linarith [exp_one_lt_d9])).trans
      (log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith)))
    have lg : log (2+b)≤3 := by linarith [log_le_sub_one_of_pos (show 0<2+b by linarith)]
    have lg' : 0≤log (2+b) := log_nonneg (by linarith)
    have z : log (2+log (2+b))/log (1/δ)≤4 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith [log_le_sub_one_of_pos (show 0<2+log (2+b) by linarith)]
    constructor
    · apply le_trans _ lo
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (min_le_right _ _) bp').trans (by linarith))
    · apply hi.trans; apply ENNReal.ofReal_le_ofReal
      change C*(1+log (2+log (2+b))/log (1/δ))≤_
      calc _ ≤ 5*C := by nlinarith only [mul_le_mul_of_nonneg_left z cp.le]
           _ ≤ 5*C*(1+b) := by nlinarith only [mul_nonneg cp.le bp]
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) bp'
  · obtain ⟨low,high⟩ := weak c ε δ hc he (lt_of_not_ge small) hd'
    constructor
    · apply le_trans _ low; apply ENNReal.ofReal_le_ofReal
      have dp : 0<1+a*b := by positivity
      apply (mul_le_mul_of_nonneg_right (min_le_left _ _) bp').trans
      apply (le_div_iff₀ dp).mpr
      have pos : 0≤k/2*(1+b) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left product pos]
    · exact high.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) bp'))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
