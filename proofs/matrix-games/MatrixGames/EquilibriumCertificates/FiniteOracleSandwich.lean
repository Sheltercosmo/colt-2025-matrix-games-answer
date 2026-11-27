import MatrixGames.EquilibriumCertificates.ComputedOraclePlan
import MatrixGames.EquilibriumCertificates.FiniteOracleUpper
import MatrixGames.EquilibriumCertificates.FiniteOracleLower
import MatrixGames.EquilibriumCertificates.ScreenedSampling

/-! # The finite optimization approximates the original pointwise benchmark

The experiment dimensions, observation grid, centered-noise list, report
lottery size and sample budgets are determined by rational input. The global
risk constraints still range over every real alternative payoff matrix.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Behavioral BlockContrast OracleBudget
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {η ε δ e : ℚ}

def plannedWindow (W : Finset ℤ) (o : Cell n m→ℝ) (A : Fin n→Fin m→ℝ) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) : ℝ≥0∞ :=
  let g := compute n m η ε δ e
  let b := compute_certified n m yp ep dp acc
  let D := gridEncoder W o (g.h:ℝ) (g.r:ℝ) (by exact_mod_cast b.rpos)
  physicalValue D yp b.ξpos A (ε:ℝ) ((δ:ℝ)+3*(g.γ:ℝ)) (sweepLength n m g.backup) g.horizon g.reports

def plannedValue (A : Fin n→Fin m→ℝ) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) : ℝ≥0∞ :=
  plannedWindow (window (compute n m η ε δ e).windowBins) (fun a => A a.1 a.2) A yp ep dp acc

private theorem ofNatMul (u : ℕ) (a : ℝ) : (u:ℝ≥0∞)*ENNReal.ofReal a=ENNReal.ofReal ((u:ℝ)*a) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg u),ENNReal.ofReal_natCast]

theorem finite_oracle_sandwich_at (W : Finset ℤ) (o : Cell n m→ℝ) (A : Fin n→Fin m→ℝ) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e)
    (over : let g := compute n m η ε δ e
      outside (H:=g.horizon) W o (g.h:ℝ) ⊆ outside (window g.windowBins) (fun a => A a.1 a.2) (g.h:ℝ)) :
    let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    let V := plannedWindow W o A yp ep dp acc
    V≤T+ENNReal.ofReal (3*(e:ℝ)) ∧ T≤V+ENNReal.ofReal (2*(e:ℝ)) := by
  let g := compute n m η ε δ e
  have b : Certified n m η ε δ e g := compute_certified n m yp ep dp acc
  let H := g.horizon
  let U := sweepLength n m g.backup
  let B := sweepLength n m g.cheapReps
  let K := H*n*m
  let r := (g.r:ℝ)
  let h := (g.h:ℝ)
  let γ := (g.γ:ℝ)
  let q := (g.q:ℝ)
  let c := sqNN (η:ℝ)
  let T := pointwise A c (ε:ℝ) (δ:ℝ)
  let V := plannedWindow W o A yp ep dp acc
  have rp : 0<r := by dsimp [r]; exact_mod_cast b.rpos
  have hp : 0<h := by dsimp [h]; exact_mod_cast b.hpos
  have gp : 0<γ := by dsimp [γ]; exact_mod_cast b.γpos
  have qp : 0<q := by dsimp [q]; exact_mod_cast b.qpos
  have small : r<(η:ℝ) := by dsimp [r]; exact_mod_cast b.small
  have yp' : 0<(η:ℝ) := by exact_mod_cast yp
  have ep' : 0<(ε:ℝ) := by exact_mod_cast ep
  have dp' : 0<(δ:ℝ) := by exact_mod_cast dp
  have acc' : 0<(e:ℝ) := by exact_mod_cast acc
  have cp : 0<c := by change 0<(η:ℝ)^2; positivity
  have Hpos : 0<H := by dsimp [H]; rw [b.horizon_eq]; omega
  let d := (K:ℝ)*(h/r+r/(2*(η:ℝ)))
  let z := (K:ℝ)*((g.ξ:ℝ)/(2*r))
  have deq : (K:ℝ≥0∞)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))=ENNReal.ofReal d := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),ofNatMul]
  have dg : d≤γ := by dsimp [d,K,H,h,r,γ]; exact_mod_cast b.risk_mesh
  have dz : z≤γ := by dsimp [z,K,H,r,γ]; exact_mod_cast b.risk_noise
  have hd : (H:ℝ)*d≤(e:ℝ) := by dsimp [d,K,H,h,r]; exact_mod_cast b.price_mesh
  have cz : ((H+U:ℕ):ℝ)*z≤(e:ℝ) := by dsimp [z,K,H,U,r]; exact_mod_cast b.price_noise
  have cap : (U:ℝ≥0∞)≤ENNReal.ofReal q*(g.cutoff:ℕ) := by
    have u : (U:ℝ)≤q*(g.cutoff:ℝ) := by dsimp [U,q]; exact_mod_cast b.cap_budget
    simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_mul qp.le] using ENNReal.ofReal_le_ofReal u
  have cheap : pointwise A c (ε:ℝ) ((δ:ℝ)/2)≤(B:ℝ≥0∞) := by
    simpa only [B,sweepLength_eq] using pointwise_le_sweep A b.cheap_pos ep' (half_pos dp') cp b.cheap_budget
  have ordinary : T≤(B:ℝ≥0∞) := (pointwise_mono_error A c _ (half_le_self dp'.le)).trans cheap
  have extra : ENNReal.ofReal q*T≤ENNReal.ofReal (e:ℝ) := by
    have pb : q*(B:ℝ)≤(e:ℝ) := by dsimp [q,B]; exact_mod_cast b.cap_price
    exact (mul_le_mul_left' ordinary _).trans (by rw [mul_comm,ofNatMul]; apply ENNReal.ofReal_le_ofReal; linarith)
  change V≤T+_ ∧ T≤V+_
  constructor
  · have ub := pointwise_to_finite_price_at (k:=g.backup) (H:=H) A yp b.ξpos ep' dp'.le gp rp small hp
      b.enough_reports b.backup_pos g.cutoff g.windowBins W o over b.horizon_eq b.backup_budget cap (deq.le.trans (ENNReal.ofReal_le_ofReal dg))
    let tail := 2*Real.exp (-((g.windowBins:ℝ)*h)^2/(2*((η:ℝ)^2+r^2)))
    have eb : (U:ℝ≥0∞)*((K:ℝ≥0∞)*ENNReal.ofReal tail)≤ENNReal.ofReal (e:ℝ) := by
      rw [ofNatMul,ofNatMul]; exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc,U,K,H,h,r,tail] using b.overflow)
    have ed : (H:ℝ≥0∞)*ENNReal.ofReal d≤ENNReal.ofReal (e:ℝ) := by rw [ofNatMul]; exact ENNReal.ofReal_le_ofReal hd
    change V≤(1+ENNReal.ofReal q)*T + ((H:ℝ≥0∞)*((K:ℝ≥0∞)*_)+(U:ℝ≥0∞)*((K:ℝ≥0∞)*ENNReal.ofReal tail)) at ub
    rw [deq,add_mul,one_mul] at ub
    exact ub.trans ((add_le_add (add_le_add_left extra _) (add_le_add ed eb)).trans_eq (by
      rw [add_assoc,←ENNReal.ofReal_add acc'.le acc'.le,←ENNReal.ofReal_add acc'.le (by positivity)]
      congr 2; ring))
  · have low := finite_price_to_pointwise (W:=W) (h:=h) (H:=H) (N:=g.reports) A o yp b.ξpos rp Hpos
      b.reports_pos ep' (show 0≤(δ:ℝ)+3*γ by positivity) gp b.backup_pos b.backup_budget
    have adjusted := (pointwise_mono_error A c (ε:ℝ) (show (δ:ℝ)+3*γ+γ+z≤(δ:ℝ)+5*γ by linarith)).trans low
    have fixed := remove_extra_error A c dp' gp cheap
    have mix : 10*γ*(B:ℝ)/(δ:ℝ)≤(e:ℝ) := by dsimp [γ,B]; exact_mod_cast b.mix_price
    have bound : ((H+U:ℕ):ℝ≥0∞)*ENNReal.ofReal z ≤ ENNReal.ofReal (e:ℝ) := by rw [ofNatMul]; exact ENNReal.ofReal_le_ofReal cz
    exact fixed.trans ((add_le_add (adjusted.trans (add_le_add_left bound V)) (ENNReal.ofReal_le_ofReal mix)).trans_eq (by
      rw [add_assoc,←ENNReal.ofReal_add acc'.le acc'.le,two_mul]))

theorem finite_oracle_sandwich (A : Fin n→Fin m→ℝ) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    let V := plannedValue A yp ep dp acc
    V≤T+ENNReal.ofReal (3*(e:ℝ)) ∧ T≤V+ENNReal.ofReal (2*(e:ℝ)) :=
  finite_oracle_sandwich_at _ _ A yp ep dp acc Subset.rfl

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
