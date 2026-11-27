import MatrixGames.EquilibriumCertificates.FiniteOracleSandwich

/-! Restoring the original confidence after one additional finite report-rounding error. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Behavioral BlockContrast OracleBudget
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {η ε δ e : ℚ}

theorem rounded_confidence_comparison (A : Fin n→Fin m→ℝ) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    let g := compute n m η ε δ e
    let b := compute_certified n m yp ep dp acc
    let D := gridEncoder (window g.windowBins) (fun q => A q.1 q.2) (g.h:ℝ) (g.r:ℝ) (Rat.cast_pos.mpr b.rpos)
    pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ) ≤
      physicalValue D yp b.ξpos A (ε:ℝ) ((δ:ℝ)+4*(g.γ:ℝ)) (sweepLength n m g.backup) g.horizon g.reports +
      ENNReal.ofReal (3*(e:ℝ)) := by
  let g := compute n m η ε δ e
  have b := compute_certified n m yp ep dp acc
  let H := g.horizon
  let U := sweepLength n m g.backup
  let B := sweepLength n m g.cheapReps
  let z := ((H*n*m:ℕ):ℝ)*((g.ξ:ℝ)/(2*(g.r:ℝ)))
  let γ := (g.γ:ℝ)
  have gp : 0<γ := Rat.cast_pos.mpr b.γpos
  have ep' : 0<(ε:ℝ) := Rat.cast_pos.mpr ep
  have dp' : 0<(δ:ℝ) := Rat.cast_pos.mpr dp
  have ap' : 0<(e:ℝ) := Rat.cast_pos.mpr acc
  have cp : 0<sqNN (η:ℝ) := by change 0<(η:ℝ)^2; positivity
  have cheap : pointwise A (sqNN (η:ℝ)) (ε:ℝ) ((δ:ℝ)/2)≤(B:ℝ≥0∞) := by
    simpa only [B,sweepLength_eq] using pointwise_le_sweep A b.cheap_pos ep' (half_pos dp') cp b.cheap_budget
  have hp : 0<H := by dsimp [H,g]; rw [b.horizon_eq]; omega
  let o := fun q : Cell n m => A q.1 q.2
  have low := finite_price_to_pointwise (W:=window g.windowBins) (h:=(g.h:ℝ)) (H:=H) A o yp b.ξpos
    (Rat.cast_pos.mpr b.rpos) hp b.reports_pos ep' (show 0≤(δ:ℝ)+4*γ by positivity) gp b.backup_pos b.backup_budget
  have dz : z≤γ := by dsimp [z,H,γ]; exact_mod_cast b.risk_noise
  have cz : ((H+U:ℕ):ℝ)*z≤(e:ℝ) := by dsimp [z,H,U]; exact_mod_cast b.price_noise
  have mix : 10*γ*(B:ℝ)/(δ:ℝ)≤(e:ℝ) := by dsimp [γ,B]; exact_mod_cast b.mix_price
  have fixed := remove_extra_error A (sqNN (η:ℝ)) dp' (show 0<6*γ/5 by positivity) cheap
  have smaller := (pointwise_mono_error A (sqNN (η:ℝ)) (ε:ℝ)
    (show (δ:ℝ)+4*γ+γ+z≤(δ:ℝ)+5*(6*γ/5) by linarith)).trans low
  have cost : (H+U:ℕ)*ENNReal.ofReal z≤ENNReal.ofReal (e:ℝ) := by
    calc _ = ENNReal.ofReal (((H+U:ℕ):ℝ)*z) := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg (H+U)),ENNReal.ofReal_natCast]
         _ ≤ _ := ENNReal.ofReal_le_ofReal cz
  have zm : 10*(6*γ/5)*B/(δ:ℝ)≤2*(e:ℝ) := by
    rw [show 10*(6*γ/5)*B/(δ:ℝ)=(6/5)*(10*γ*B/(δ:ℝ)) by ring]
    linarith
  refine fixed.trans ((add_le_add (smaller.trans (add_le_add_left cost _)) (ENNReal.ofReal_le_ofReal zm)).trans_eq ?_)
  rw [add_assoc,←ENNReal.ofReal_add ap'.le (by positivity)]
  congr 2; ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
