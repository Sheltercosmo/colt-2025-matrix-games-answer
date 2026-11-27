import MatrixGames.EquilibriumCertificates.EmpiricalSaddleValidation
import MatrixGames.EquilibriumCertificates.TypicalGaussianBoardLowerBound

/-! # Sample sizes for the two-sweep Gaussian learner

Rounding costs one extra pass per cell. An inverse polynomial validation
error is small enough to charge the final sweep on typical boards.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

def confidenceBase (n : ℕ) (δ : ℝ) := 4*((n:ℝ)+1)^8/δ
def training (n : ℕ) (c : ℝ≥0) (ε δ : ℝ) := ⌈2048*(c:ℝ)*log (confidenceBase n δ)/(n*ε^2)⌉₊+1
def finalSize (n : ℕ) (c : ℝ≥0) (ε δ : ℝ) := ⌈8*(c:ℝ)*log (confidenceBase n δ)/ε^2⌉₊+1

private theorem base_ge_one (n : ℕ) {δ : ℝ} (hd : 0<δ) (small : δ≤1) : 1≤confidenceBase n δ := by
  have p := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)] : 1≤(n:ℝ)+1) (n:=8)
  unfold confidenceBase
  apply (le_div_iff₀ hd).mpr
  linarith

theorem training_tail (n : ℕ) [NeZero n] (c : ℝ≥0) (hc : 0<c) {ε δ : ℝ} (he : 0<ε)
    (hd : 0<δ) (small : δ≤1) :
    exp (-((n:ℝ)*training n c ε δ*ε^2)/(1024*c)) ≤ 1/confidenceBase n δ := by
  have posn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have lg := log_nonneg (base_ge_one n hd small)
  have C : 0<(c:ℝ) := hc
  have hc' : (0:ℝ)<1024*c := by positivity
  have hk : 2048*(c:ℝ)*log (confidenceBase n δ) ≤ (training n c ε δ:ℝ)*(n*ε^2) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<n*ε^2)).mp
    exact (Nat.le_ceil _).trans (by simp [training])
  rw [one_div,←exp_log (show 0<confidenceBase n δ from lt_of_lt_of_le zero_lt_one (base_ge_one n hd small)),
    ←exp_neg]
  apply exp_le_exp.mpr
  rw [neg_div,neg_le_neg_iff,le_div_iff₀ hc']
  nlinarith only [hk,mul_nonneg C.le lg]

private theorem degree_bound (n : ℕ) : (n:ℝ)^2 ≤ ((n:ℝ)+1)^8 := by
  have pos := (Nat.cast_nonneg n : (0:ℝ)≤n)
  have b := one_le_pow₀ (show 1≤(n:ℝ)+1 by linarith) (n:=6)
  have h := mul_le_mul_of_nonneg_left b (sq_nonneg ((n:ℝ)+1))
  rw [←pow_add] at h
  nlinarith

private theorem base_ratio (n : ℕ) {δ : ℝ} (hd : 0<δ) :
    (n:ℝ)^2*2*(1/confidenceBase n δ) ≤ δ/2 := by
  have z : 0<((n:ℝ)+1)^8 := by positivity
  unfold confidenceBase
  rw [one_div_div,← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (by norm_num) z)).mpr
  nlinarith [mul_le_mul_of_nonneg_right (degree_bound n) hd.le]

theorem fast_rate (n : ℕ) [NeZero n] (c : ℝ≥0) (hc : 0<c) {ε δ : ℝ} (he : 0<ε)
    (hd : 0<δ) (small : δ≤1) :
    risk n (training n c ε δ) c ε ≤ ENNReal.ofReal ((n:ℝ)^2*2*(1/confidenceBase n δ)) := by
  have np : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have kp : (0:ℝ)<(training n c ε δ:ℝ) := by unfold training; positivity
  have cp : 0<(c:ℝ) := hc
  have eq : -(ε/4)^2/(2*(32*(c:ℝ)/n/(training n c ε δ))) =
      -((n:ℝ)*training n c ε δ*ε^2)/(1024*c) := by field_simp; ring
  unfold risk
  rw [eq]
  have calc' := mul_le_mul_of_nonneg_left (training_tail n c hc he hd small) (show 0≤(n:ℝ)^2*2 by positivity)
  simpa [sq,ENNReal.ofReal_mul, mul_assoc] using ENNReal.ofReal_le_ofReal calc'

def commonRule (n : ℕ) [NeZero n] (c : ℝ≥0) (ε δ : ℝ) : Rule n n :=
  learner (training n c ε δ) (finalSize n c ε δ) ε

theorem commonRule_correct (n : ℕ) [NeZero n] (c : ℝ≥0) (hc : 0<c) {ε δ : ℝ}
    (he : 0<ε) (hd : 0<δ) (small : δ≤1) : globallyCorrect (commonRule n c ε δ) c ε δ := by
  apply learner_correct _ _ (Nat.succ_pos _) (Nat.succ_pos _) he hd hc
    ((fast_rate n c hc he hd small).trans (ENNReal.ofReal_le_ofReal (base_ratio n hd)))
  have np : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have lebase : 2*(n:ℝ)*n/(δ/2) ≤ confidenceBase n δ := by
    unfold confidenceBase
    apply (div_le_div_iff₀ (half_pos hd) hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right (degree_bound n) hd.le]
  have lg := Real.log_le_log (by positivity) lebase
  have count : 8*(c:ℝ)*log (confidenceBase n δ) ≤ (finalSize n c ε δ:ℝ)*ε^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos he)).mp
    exact (Nat.le_ceil _).trans (by simp [finalSize])
  exact (mul_le_mul_of_nonneg_left lg (by positivity)).trans count

private theorem base_log_growth {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, log (confidenceBase n δ) ≤ 17*log n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4/δ),
    eventually_ge_atTop (2:ℕ)] with n hδ hn
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have na : (2:ℝ)≤n := by exact_mod_cast hn
  have pow : (n:ℝ)+1≤(n:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤(n:ℝ)-2 by linarith) np.le]
  have ln := Real.log_le_log (by positivity) pow
  have ld := Real.log_le_log (by positivity) hδ
  rw [Real.log_pow] at ln
  have val : confidenceBase n δ = (4/δ)*((n:ℝ)+1)^8 := by unfold confidenceBase; ring
  rw [val,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast at *
  linarith

theorem inverse_degree (n : ℕ) [NeZero n] {δ : ℝ} (_hd : 0<δ) (small : δ≤1) :
    (n:ℝ)^2*2*(1/confidenceBase n δ) ≤ 1/(n:ℝ)^4 := by
  have np : (1:ℝ)≤n := by exact_mod_cast NeZero.pos n
  have two := one_le_pow₀ (show 1≤(n:ℝ)+1 by linarith) (n:=2)
  have pow := pow_le_pow_left₀ ((Nat.cast_nonneg n : (0:ℝ)≤n)) (show (n:ℝ)≤n+1 by linarith) 6
  have compare : (n:ℝ)^6 ≤ ((n:ℝ)+1)^8 := by
    exact pow.trans (by simpa [←pow_add] using mul_le_mul_of_nonneg_left two (show 0≤((n:ℝ)+1)^6 by positivity))
  unfold confidenceBase
  rw [one_div_div,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left small (show 0≤(n:ℝ)^6 by positivity),compare]


private theorem cost_bounds (n : ℕ) [NeZero n] (c : ℝ≥0) (ε δ : ℝ) (he : 0<ε)
    (hd : 0<δ) (small : δ≤1) :
    (training n c ε δ:ℝ) ≤ 2048*c*log (confidenceBase n δ)/(n*ε^2)+2 ∧
    (finalSize n c ε δ:ℝ) ≤ 8*c*log (confidenceBase n δ)/ε^2+2 := by
  have lg := log_nonneg (base_ge_one n hd small)
  constructor
  · unfold training
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0≤2048*(c:ℝ)*log (confidenceBase n δ)/(n*ε^2) by positivity)]
  · unfold finalSize
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0≤8*(c:ℝ)*log (confidenceBase n δ)/ε^2 by positivity)]

private theorem fast_first (n : ℕ) [NeZero n] {δ : ℝ} (hd : 0<δ) (small : δ≤1) (c : ℝ≥0)
    {ε : ℝ} (he : 0<ε) (hc : 0<c) :
    risk n (training n c ε δ) c ε ≤ ENNReal.ofReal (1/(n:ℝ)) := by
  have np : (1:ℝ)≤n := by exact_mod_cast NeZero.pos n
  have h : (n:ℝ) ≤ (n:ℝ)^4 := by
    calc
      (n:ℝ) = (n:ℝ)*1 := by ring
      _ ≤ (n:ℝ)*((n:ℝ)^3) := mul_le_mul_of_nonneg_left (one_le_pow₀ np) (by positivity)
      _ = _ := by ring
  exact (fast_rate n c hc he hd small).trans <| ENNReal.ofReal_le_ofReal <|
    (inverse_degree n hd small).trans (one_div_le_one_div_of_le (by positivity) h)

theorem cost_on_easy_boards (η δ : ℝ) (hp : 0<η) (hd : 0<δ) (small : δ≤1)
    (ε : ℕ→ℝ) (ep : ∀ n,0<ε n) (rate : Tendsto (fun n : ℕ => ε n*sqrt n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (A : Fin n→Fin n→ℝ) (E : CellLaws A (BlockContrast.sqNN η)),
      law E (poorPilot A (ε n) (training n (BlockContrast.sqNN η) (ε n) δ)) ≤ ENNReal.ofReal (1/(n:ℝ)) →
      expected (commonRule n (BlockContrast.sqNN η) (ε n) δ) E ≤
        ENNReal.ofReal (100000*gaussianBudget n η (ε n)) := by
  let c := BlockContrast.sqNN η
  have cp : 0<c := (sq_pos_of_pos hp : 0<η^2)
  have r2 : Tendsto (fun n : ℕ => (ε n*sqrt n)^2) atTop (𝓝 0) := by
    simpa using rate.pow 2
  have lg : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [r2.eventually_le_const (sq_pos_of_pos hp),lg.eventually_ge_atTop 1,base_log_growth hd,
    eventually_ge_atTop (1:ℕ)] with n sz ln L npn
  intro has A E pilot
  have np : (0:ℝ)<n := by exact_mod_cast npn
  have nn : (1:ℝ)≤n := by exact_mod_cast npn
  let k := training n c (ε n) δ
  let k' := finalSize n c (ε n) δ
  have riskle := fast_first n hd small c (ep n) cp
  have risk2 : law E (poorPilot A (ε n) k)+risk n k c (ε n) ≤ ENNReal.ofReal (2/(n:ℝ)) := by
    refine (add_le_add pilot riskle).trans_eq ?_
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have ctrl := (learner_expected k k' (Nat.succ_pos _) (Nat.succ_pos _) (ep n) cp E).trans
    (add_le_add_left (mul_le_mul_left' risk2 _) _)
  have qb : 2*(n:ℝ)^2*k+(n:ℝ)^2*k'*(2/(n:ℝ)) ≤ 100000*gaussianBudget n η (ε n) := by
    obtain ⟨kt,kf⟩ := cost_bounds n c (ε n) δ (ep n) hd small
    have coeff1 : 0≤2*(n:ℝ)^2 := by positivity
    have coeff2 : 0≤(n:ℝ)^2*(2/(n:ℝ)) := by positivity
    have block := add_le_add (mul_le_mul_of_nonneg_left kt coeff1) (mul_le_mul_of_nonneg_left kf coeff2)
    have s : 0<(ε n)^2 := sq_pos_of_pos (ep n)
    have rewriteU : 2*(n:ℝ)^2*(2048*(c:ℝ)*log (confidenceBase n δ)/(n*(ε n)^2)+2)+
        ((n:ℝ)^2*(2/(n:ℝ)))*(8*(c:ℝ)*log (confidenceBase n δ)/(ε n)^2+2) =
        (4112*(n:ℝ)*η^2*log (confidenceBase n δ))/(ε n)^2+4*(n:ℝ)^2+4*n := by
      change 2*(n:ℝ)^2*(2048*η^2*log _/(n*(ε n)^2)+2)+_ = _
      dsimp [c,BlockContrast.sqNN]
      field_simp; ring
    rw [rewriteU] at block
    have sqr : (ε n*sqrt n)^2=(ε n)^2*n := by rw [mul_pow,sq_sqrt np.le]
    rw [sqr] at sz
    have L' := mul_le_mul_of_nonneg_left L (show 0≤4112*(n:ℝ)*η^2 by positivity)
    have sz' := mul_le_mul_of_nonneg_left sz np.le
    have ln' := mul_le_mul_of_nonneg_left ln (show 0≤(n:ℝ)*η^2 by positivity)
    have dim : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr nn) np.le]
    have dim' := mul_le_mul_of_nonneg_right dim s.le
    calc
      _ = 2*(n:ℝ)^2*k+((n:ℝ)^2*(2/n))*k' := by ring
      _ ≤ _ := block
      _ ≤ _ := by
        unfold gaussianBudget
        field_simp
        apply (div_le_div_iff_of_pos_right s).mpr
        nlinarith only [L',sz',ln',dim']
  apply ctrl.trans
  have emb : ENNReal.ofReal (2*(n:ℝ)^2*k+(n:ℝ)^2*k'*(2/(n:ℝ))) =
      (length n k+length n k:ℕ)+(length n k':ℝ≥0∞)*ENNReal.ofReal (2/(n:ℝ)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity : 0≤(n:ℝ)^2*k'),ENNReal.ofReal_mul (by positivity : 0≤(n:ℝ)^2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    simp [sweepLength_eq,length,ENNReal.ofReal_pow, sq,two_mul,add_mul,mul_add,
      mul_assoc,mul_comm,mul_left_comm,ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  rw [←emb]
  exact ENNReal.ofReal_le_ofReal qb

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
