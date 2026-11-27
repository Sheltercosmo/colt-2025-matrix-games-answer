import MatrixGames.EquilibriumCertificates.ShortSideMinimax
import MatrixGames.EquilibriumCertificates.AllConfidenceMinimaxLower

/-! # All-confidence minimax complexity for games of fixed short dimension -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open Real
open scoped ENNReal NNReal
noncomputable section

def discoveryLowerFactor : ℝ := 4000256+9*extractionConstant

def shortSideUpperFactor (s : ℕ) : ℝ :=
  (2+2*confidenceEpisodeFactor)*(4096*shortSideFactor s+1)

theorem discoveryLowerFactor_pos : 0<discoveryLowerFactor := by
  unfold discoveryLowerFactor; linarith [extractionConstant_pos]

theorem shortSideFactor_nonneg (s : ℕ) (hs : 0<s) : 0≤shortSideFactor s := by
  have z : (1:ℝ)≤s := by exact_mod_cast hs
  have l : 0≤log (2*s) := log_nonneg (by linarith)
  unfold shortSideFactor; positivity

theorem shortSideUpperFactor_pos (s : ℕ) (hs : 0<s) : 0<shortSideUpperFactor s := by
  have h := shortSideFactor_nonneg s hs
  have c := confidenceEpisodeFactor_pos
  unfold shortSideUpperFactor; positivity

variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]

/-- For every fixed shorter side, one algorithm attains the explicit
all-confidence discovery and statistics profile up to a factor uniform in
the longer side, noise scale, accuracy, and success probability. -/
theorem short_side_all_confidences {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (hd' : δ<1) :
    allConfidenceBenchmark n m c ε δ ≤ ENNReal.ofReal discoveryLowerFactor*minimax n m c ε δ ∧
    minimax n m c ε δ ≤ ENNReal.ofReal (shortSideUpperFactor (min n m))*allConfidenceBenchmark n m c ε δ := by
  have sf := shortSideFactor_nonneg (min n m) (lt_min (NeZero.pos n) (NeZero.pos m))
  have C := confidenceEpisodeFactor_pos
  constructor
  · rw [discoveryLowerFactor,ENNReal.ofReal_add (by norm_num) (by linarith [extractionConstant_pos]),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9)]
    simpa only [ENNReal.ofReal_ofNat] using all_confidence_minimax_lower (n:=n) (m:=m) hc he hd hd'
  · have base := fixed_short_side_baseline (n:=n) (m:=m) hc he
    have upper := minimax_all_confidences_of_baseline hc he hd hd' _ base
    rw [shortSideUpperFactor,ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_add (by norm_num) (by linarith),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4096)]
    simp only [ENNReal.ofReal_ofNat,ENNReal.ofReal_one]
    convert upper using 1; ring

/-- The constants are absolute for two columns or two rows. -/
theorem two_column_minimax_all_confidences (thin : min n m=2) {ε δ : ℝ} {c : ℝ≥0}
    (hc : 0<c) (he : 0<ε) (hd : 0<δ) (hd' : δ<1) :
    allConfidenceBenchmark n m c ε δ ≤ ENNReal.ofReal discoveryLowerFactor*minimax n m c ε δ ∧
    minimax n m c ε δ ≤ ENNReal.ofReal (shortSideUpperFactor 2)*allConfidenceBenchmark n m c ε δ := by
  simpa only [thin] using short_side_all_confidences (n:=n) (m:=m) hc he hd hd'

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
