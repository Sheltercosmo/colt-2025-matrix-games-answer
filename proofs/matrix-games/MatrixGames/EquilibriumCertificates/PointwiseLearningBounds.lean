import MatrixGames.EquilibriumCertificates.NamedCertificateBudget
import MatrixGames.EquilibriumCertificates.RandomBoardCertificates

/-! # Pointwise learning on rectangular and random games -/
namespace GameUniqueness.EquilibriumCertificates
open MeasureTheory Real Filter AdaptiveExperiment
open scoped ENNReal NNReal Topology
noncomputable section

theorem confidence_log_le {δ : ℝ} (hd : 0<δ) (small : δ≤1/10) :
    log (16/δ) ≤ 3 * log (1/δ) := by
  have h4 : (4:ℝ) ≤ 1/δ := (le_div_iff₀ hd).mpr (by linarith)
  have hb := log_le_log (by norm_num : (0:ℝ)<4) h4
  rw [show 16/δ = (4*4)*(1/δ) by ring, log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) (by norm_num)]
  linarith

/-- An explicit bound for the original pointwise experiment on every real
rectangular board, obtained by specializing the named verifier to an exact saddle. -/
theorem rectangular_pointwise_upper {n m : ℕ} [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {ε δ : ℝ} {c : ℝ≥0} (he : 0<ε) (hc : 0<c)
    (hd : 0<δ) (small : δ≤1/10) :
    pointwise A c ε δ ≤ 24*(n*m:ℕ) + 27648*ENNReal.ofReal (log (1/δ))*
      ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2) := by
  let x := selectedStrict A he
  have H := NamedFamily.pointwise_named_upper x he hc hd (by linarith)
  have s := selected_cost_bounds A he (sqrt c)
  have f : (footprint x:ℝ≥0∞) ≤ (n*m:ℕ) := by exact_mod_cast (by simpa [x] using s.1 :
    footprint x ≤ n*m)
  have p : precision (sqrt c) x ≤ ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2) := by
    simpa [Real.sq_sqrt c.2,x] using s.2
  have l : ENNReal.ofReal (log (16/δ)) ≤ 3*ENNReal.ofReal (log (1/δ)) := by
    calc
      _ ≤ ENNReal.ofReal (3*log (1/δ)) := ENNReal.ofReal_le_ofReal (confidence_log_le hd small)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  refine H.trans (add_le_add (mul_le_mul_left' f _) ?_)
  refine (mul_le_mul' (mul_le_mul_left' l 9216) p).trans_eq ?_
  rw [← mul_assoc]
  norm_num

end
end GameUniqueness.EquilibriumCertificates
