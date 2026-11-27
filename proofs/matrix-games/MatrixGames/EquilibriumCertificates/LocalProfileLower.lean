import MatrixGames.EquilibriumCertificates.LocalWindowBudget
import MatrixGames.EquilibriumCertificates.FiniteOracleCompression

/-! # Every global competitive procedure dominates the finite local profile -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open MeasureTheory Set Behavioral ReportLottery FiniteChannel BlockContrast UniformSmoothing
open scoped NNReal ENNReal
noncomputable section
variable {n m H N k : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ} {ε δ γ q r h v : ℝ}

set_option maxHeartbeats 1500000 in
theorem value_le_competitive (yp : 0<η) (xp : 0<ξ) (he : 0<ε) (dp : 0≤δ) (gp : 0<γ)
    (rp : 0<r) (small : r<(η:ℝ)) (hp : 0<h) (Nfit : enough n m N γ) (kp : 0<k)
    (deadline J pad : ℕ) (room : v≤pad*h) (heq : H=deadline+sweepLength n m k+1)
    (sweepBudget : 8*(η:ℝ)^2*Real.log (2*n*m/γ)≤(k:ℝ)*ε^2)
    (capBudget : (sweepLength n m k:ℝ≥0∞)≤ENNReal.ofReal q*deadline)
    (riskBudget : (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))≤ENNReal.ofReal γ)
    (d : Matrix n m→ℝ≥0∞) (t₀ e : ℝ≥0∞) (t₀pos : 0<t₀)
    (floor : ∀ A : Matrix n m,t₀≤pointwise A (sqNN (η:ℝ)) ε δ) (den : ∀ A,pointwise A (sqNN (η:ℝ)) ε δ≤d A)
    (dfin : ∀ A,d A≠⊤)
    (money : H*((H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ)))))+
      (sweepLength n m k:ℕ)*((H*n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-((J:ℝ)*h)^2/(2*((η:ℝ)^2+r^2)))))≤e*t₀) :
    value (window (J+pad)) v h r rp yp xp ε (δ+3*γ) (sweepLength n m k) H N d ≤
      (1+ENNReal.ofReal q)*competitive n m (sqNN (η:ℝ)) ε δ+e := by
  let c := sqNN (η:ℝ)
  have yp' : 0<(η:ℝ) := by exact_mod_cast yp
  have cp : 0<c := by change 0<(η:ℝ)^2; positivity
  let W := window (J+pad)
  let K := H*n*m
  let U := sweepLength n m k
  let V := (K:ℝ≥0∞)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))
  let tail := (K:ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-((J:ℝ)*h)^2/(2*((η:ℝ)^2+r^2))))
  have Up : 0<U := by dsimp [U]; rw [sweepLength_eq]; exact Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) kp
  have Hp : 0<H := by omega
  unfold competitive; rw [ENNReal.mul_iInf_of_ne (show 1+ENNReal.ofReal q≠0 by simp)
    (show 1+ENNReal.ofReal q≠⊤ by finiteness),ENNReal.iInf_add]
  apply le_iInf; intro P
  let Q := deadlineSweep P.val deadline k
  have safe := deadlineSweep_global P.1 deadline kp he dp gp cp (fun B E => (P.2 B E).2) sweepBudget
  have bounded : before Q H := by
    apply before_of_stops; intro w; refine ⟨deadline+U,by dsimp [U]; omega,?_⟩
    exact (deadlineSweep_stops_iff P.1 deadline k w _).mpr (.inr ⟨by omega,rfl⟩)
  apply iSup_le; intro o
  let D := gridEncoder W o h r rp
  obtain ⟨T,good⟩ := oracle_compression Q bounded Hp W o rp small hp he gp Nfit
  have valid : physicalGood T D yp xp ε (δ+3*γ) := by
    intro B f
    let E := netOracle B yp xp f
    have err := (good B E U).1
    have b := (safe B (admissibleCells E rp small)).2
    apply (ENNReal.ofReal_le_ofReal_iff (show 0≤δ+3*γ by positivity)).mp
    refine err.trans ((add_le_add_right (add_le_add b riskBudget) _).trans_eq ?_)
    rw [←ENNReal.ofReal_add (add_nonneg dp gp.le) gp.le,←ENNReal.ofReal_add (by positivity) gp.le]; congr 1; ring
  refine (iInf_le (fun T : {T : Public (Cell n m) W n m N H // physicalGood T D yp xp ε (δ+3*γ)} =>
    price T.1 o v h r rp yp xp ε U d) ⟨T,valid⟩).trans ?_
  apply iSup_le; intro B
  have denpos := t₀pos.trans_le ((floor B).trans (den B))
  apply (ENNReal.div_le_iff denpos.ne' (dfin B)).mpr
  apply iSup_le; intro f
  let E := netOracle B.val yp xp f
  let F := admissibleCells E rp small
  have time := deadline_expected P.1 deadline kp (ENNReal.ofReal q) capBudget F
  have trueTime := ratio_of_rule P.1 B.1 (t₀pos.trans_le (floor B)) (ne_top_of_le_ne_top (dfin B) (den B)) F
  have num := (good B.1 E U).2
  have per := (measure_mono (window_subset hp J pad room B.2)).trans (outside_reference E rp hp J H)
  have bcost : ENNReal.ofReal (observableCost T (channel D E) ε U) ≤
      (1+ENNReal.ofReal q)*(ruleRatio P.1 c ε δ*pointwise B.1 c ε δ)+((H:ℝ≥0∞)*V+U*tail) :=
    num.trans ((add_le_add (add_le_add_right (time.trans (mul_le_mul_left' trueTime _)) _) (mul_le_mul_left' per _)).trans_eq (add_assoc ..))
  refine bcost.trans ?_
  rw [add_mul ((1+ENNReal.ofReal q)*ruleRatio P.1 c ε δ) e,mul_assoc]
  exact add_le_add (mul_le_mul_left' (mul_le_mul_left' (den B) _) _) (money.trans (mul_le_mul_left' ((floor B).trans (den B)) _))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
