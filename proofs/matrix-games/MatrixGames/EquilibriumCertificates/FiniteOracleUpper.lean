import MatrixGames.EquilibriumCertificates.FiniteOracleObjective
import MatrixGames.EquilibriumCertificates.FiniteOracleCompression
import MatrixGames.EquilibriumCertificates.ReferenceOverflow

/-! # Compressing a near-optimal adaptive rule at its reference board -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Behavioral ReportLottery BlockContrast UniformSmoothing
open scoped NNReal ENNReal
noncomputable section
variable {n m H N k : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ} {ε δ γ q r h : ℝ}

theorem pointwise_to_finite_price_at (A : Fin n→Fin m→ℝ) (ep : 0<η) (xp : 0<ξ)
    (he : 0<ε) (dp : 0≤δ) (gp : 0<γ) (rp : 0<r) (small : r<(η:ℝ)) (hp : 0<h)
    (Nfit : enough n m N γ) (kpos : 0<k) (deadline J : ℕ) (W : Finset ℤ) (o : Cell n m→ℝ)
    (over : outside (H:=H) W o h ⊆ outside (window J) (fun a => A a.1 a.2) h) (heq : H=deadline+sweepLength n m k+1)
    (sweepBudget : 8*(η:ℝ)^2*Real.log (2*n*m/γ)≤(k:ℝ)*ε^2)
    (capBudget : (sweepLength n m k:ℝ≥0∞)≤ENNReal.ofReal q*deadline)
    (riskBudget : (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))≤ENNReal.ofReal γ) :
    let D := gridEncoder W o h r rp
    let d := (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))
    let U := sweepLength n m k
    let b := (H*n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-((J:ℝ)*h)^2/(2*((η:ℝ)^2+r^2))))
    physicalValue D ep xp A ε (δ+3*γ) U H N ≤
      (1+ENNReal.ofReal q)*pointwise A (sqNN (η:ℝ)) ε δ+(H*d+U*b) := by
  let c := sqNN (η:ℝ)
  have ep' : 0<(η:ℝ) := by exact_mod_cast ep
  have cp : 0<c := by change 0<(η:ℝ)^2; positivity
  let D := gridEncoder W o h r rp
  let d := (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))
  let U := sweepLength n m k
  have Upos : 0<U := by dsimp [U]; rw [sweepLength_eq]; exact Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) kpos
  have Hpos : 0<H := by omega
  dsimp only
  unfold pointwise
  rw [ENNReal.mul_iInf_of_ne (show 1+ENNReal.ofReal q≠0 by simp) (show 1+ENNReal.ofReal q≠⊤ by finiteness),
    ENNReal.iInf_add]
  apply le_iInf
  intro P
  let Q := deadlineSweep P.1 deadline k
  have safe := deadlineSweep_global P.1 deadline kpos he dp gp cp (fun B E => (P.2 B E).2) sweepBudget
  have capped : before Q H := by
    apply before_of_stops
    intro w; refine ⟨deadline+U,by dsimp [U]; omega,?_⟩
    exact (deadlineSweep_stops_iff P.1 deadline k w _).mpr (.inr ⟨by omega,rfl⟩)
  obtain ⟨T,good⟩ := oracle_compression Q capped Hpos W o rp small hp he gp Nfit
  have tg : physicalGood T D ep xp ε (δ+3*γ) := by
    intro B f
    let E := netOracle B ep xp f
    let F := admissibleCells E rp small
    have controlled := (good B E U).1
    have ideal := (safe B F).2
    apply (ENNReal.ofReal_le_ofReal_iff (show 0≤δ+3*γ by positivity)).mp
    refine controlled.trans ((add_le_add_right (add_le_add ideal riskBudget) _).trans_eq ?_)
    rw [←ENNReal.ofReal_add (add_nonneg dp gp.le) gp.le,←ENNReal.ofReal_add (by positivity) gp.le]
    congr 1; ring
  refine (iInf_le (fun t : {t : Public (Cell n m) W n m N H // physicalGood t D ep xp ε (δ+3*γ)} =>
      physicalPrice t.1 D ep xp A ε U) ⟨T,tg⟩).trans ?_
  apply iSup_le; intro f
  let E := netOracle A ep xp f
  let F := admissibleCells E rp small
  have bounded := (good A E U).2
  have time := deadline_expected P.1 deadline kpos (ENNReal.ofReal q) capBudget F
  have worst := time.trans (mul_le_mul_left' (le_iSup (fun M : CellLaws A c => expected P.1 M) F) _)
  exact bounded.trans ((add_le_add (add_le_add_right worst _) (mul_le_mul_left' ((measure_mono over).trans (outside_reference E rp hp J H)) _)).trans_eq (add_assoc ..))

theorem pointwise_to_finite_price (A : Fin n→Fin m→ℝ) (ep : 0<η) (xp : 0<ξ)
    (he : 0<ε) (dp : 0≤δ) (gp : 0<γ) (rp : 0<r) (small : r<(η:ℝ)) (hp : 0<h)
    (Nfit : enough n m N γ) (kpos : 0<k) (deadline J : ℕ) (heq : H=deadline+sweepLength n m k+1)
    (sweepBudget : 8*(η:ℝ)^2*Real.log (2*n*m/γ)≤(k:ℝ)*ε^2)
    (capBudget : (sweepLength n m k:ℝ≥0∞)≤ENNReal.ofReal q*deadline)
    (riskBudget : (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))≤ENNReal.ofReal γ) :
    let D := gridEncoder (window J) (fun a => A a.1 a.2) h r rp
    let d := (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))
    let U := sweepLength n m k
    let b := (H*n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-((J:ℝ)*h)^2/(2*((η:ℝ)^2+r^2))))
    physicalValue D ep xp A ε (δ+3*γ) U H N ≤
      (1+ENNReal.ofReal q)*pointwise A (sqNN (η:ℝ)) ε δ+(H*d+U*b) :=
  pointwise_to_finite_price_at A ep xp he dp gp rp small hp Nfit kpos deadline J _ _ Subset.rfl heq sweepBudget capBudget riskBudget

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
