import MatrixGames.EquilibriumCertificates.CompetitiveCost
import MatrixGames.EquilibriumCertificates.PointwiseConfidenceContinuity
import MatrixGames.EquilibriumCertificates.PairedActionCoverage

/-! # Restoring confidence for a single learner on every matrix

Mixing with a fixed, more reliable procedure repairs a uniform excess risk.
The cost is measured against the pointwise benchmark at the requested
confidence, including on matrices with the smallest benchmark.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {c : ℝ≥0} {ε δ : ℝ}

theorem ratio_from_expected (P : Rule n m) {v : ℝ} (vn : 0≤v)
    (acc : ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c),
      expected P E≤ENNReal.ofReal (v*(pointwise A c ε δ).toReal)) :
    ruleRatio P c ε δ≤ENNReal.ofReal v := by
  apply iSup_le
  intro A
  apply ENNReal.div_le_of_le_mul
  apply iSup_le
  intro E
  exact (acc A E).trans (by rw [ENNReal.ofReal_mul vn]; gcongr; exact ENNReal.ofReal_toReal_le)

theorem near_optimal_common_rule {v : ℝ} (pos : 0<v)
    (finite : ∀ A : Fin n→Fin m→ℝ, pointwise A c ε δ≠⊤)
    (nonzero : ∀ A : Fin n→Fin m→ℝ, pointwise A c ε δ≠0)
    (near : competitive n m c ε δ<ENNReal.ofReal v) :
    ∃ P : Rule n m, globallyCorrect P c ε δ ∧ ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c),
      expected P E≤ENNReal.ofReal (v*(pointwise A c ε δ).toReal) := by
  obtain ⟨P,hP⟩ := iInf_lt_iff.mp near
  refine ⟨P.1,P.2,fun A E => ?_⟩
  rw [ENNReal.ofReal_mul pos.le,ENNReal.ofReal_toReal (finite A)]
  have ub := (named_ratio_le P.1 A c ε δ).trans hP.le
  exact (le_iSup (fun F : CellLaws A c => expected P.1 F) E).trans ((ENNReal.div_le_iff (nonzero A) (finite A)).mp ub)

theorem restore_common_confidence {P Q : Rule n m} {d v U t₀ : ℝ} (dp : 0<δ) (hp : 0<d)
    (vn : 0≤v) (un : 0≤U) (tp : 0<t₀)
    (safe : globallyCorrect P c ε (δ+d)) (backup : globallyCorrect Q c ε (δ/2))
    (mainCost : ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c),
      expected P E≤ENNReal.ofReal (v*(pointwise A c ε δ).toReal))
    (backupCost : ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c), expected Q E≤ENNReal.ofReal U)
    (floor : ∀ A : Fin n→Fin m→ℝ, t₀≤(pointwise A c ε δ).toReal) :
    competitive n m c ε δ≤ENNReal.ofReal (v+(2*d/δ)*U/t₀) := by
  let w := d/(d+δ/2)
  have wp : 0<w := by dsimp [w]; positivity
  have w1 : w<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have idw : w*(d+δ/2)=d := div_mul_cancel₀ _ (by positivity)
  have mix := mixed_global backup safe (by positivity) (by positivity) wp w1
  have risk : w*(δ/2)+(1-w)*(δ+d)=δ := by nlinarith [idw]
  rw [risk] at mix
  have wu : w≤2*d/δ := (le_div_iff₀ dp).mpr (by nlinarith [mul_nonneg wp.le hp.le])
  apply (competitive_le mix).trans
  apply ratio_from_expected _ (by positivity)
  intro A E
  let t := (pointwise A c ε δ).toReal
  have tn : 0≤t := ENNReal.toReal_nonneg
  have price : 0≤(2*d/δ)*U := by positivity
  have amort := mul_le_mul_of_nonneg_left (floor A) (div_nonneg price tp.le)
  have spend : w*U+(1-w)*(v*t)≤(v+(2*d/δ)*U/t₀)*t := by
    have one : (2*d/δ*U/t₀)*t₀=2*d/δ*U := div_mul_cancel₀ _ tp.ne'
    change (2*d/δ*U/t₀)*t₀≤(2*d/δ*U/t₀)*t at amort
    rw [one] at amort
    nlinarith [mul_nonneg wp.le (mul_nonneg vn tn),mul_le_mul_of_nonneg_right wu un]
  rw [mixed_expected _ _ wp w1]
  refine (add_le_add (mul_le_mul_left' (backupCost A E) _) (mul_le_mul_left' (mainCost A E) _)).trans ?_
  rw [←ENNReal.ofReal_mul wp.le,←ENNReal.ofReal_mul (sub_nonneg.mpr w1.le),
    ←ENNReal.ofReal_add (mul_nonneg wp.le un) (mul_nonneg (sub_nonneg.mpr w1.le) (mul_nonneg vn tn))]
  exact ENNReal.ofReal_le_ofReal spend

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
