import MatrixGames.EquilibriumCertificates.ComputableAdaptationProfile
import MatrixGames.EquilibriumCertificates.ComputableLocalPolicies

/-! # Computing a local table from the free-center profile -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment LocalProfile
open scoped ENNReal

variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
  {η ε δ e accuracy : ℚ}

/-- A strictly feasible price obtained from the upper endpoint of the rational enclosure. -/
def computedPrice (n m : ℕ) (η ε δ e accuracy : ℚ) : ℚ :=
  (profileBracket n m η ε δ e accuracy).2+accuracy

theorem computedPrice_bounds (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (acc : 0<e) (prec : 0<accuracy) :
    (calibratedValue n m yp ep dp acc).toReal < (computedPrice n m η ε δ e accuracy:ℝ) ∧
    (computedPrice n m η ε δ e accuracy:ℝ) ≤ (calibratedValue n m yp ep dp acc).toReal+2*(accuracy:ℝ) := by
  let b := profileBracket n m η ε δ e accuracy
  obtain ⟨lb,ub,wd,_⟩ := profileBracket_correct (n:=n) (m:=m) yp ep dp di acc prec
  change (b.1:ℝ)≤_ at lb
  change _≤(b.2:ℝ) at ub
  change b.2-b.1≤accuracy at wd
  have width : (b.2:ℝ)-(b.1:ℝ)≤(accuracy:ℝ) := by exact_mod_cast wd
  have pos : 0<(accuracy:ℝ) := Rat.cast_pos.mpr prec
  change _ < ((b.2+accuracy:ℚ):ℝ) ∧ ((b.2+accuracy:ℚ):ℝ)≤_
  rw [Rat.cast_add]
  constructor <;> linarith

/-- A single price, computed solely from the public parameters, produces a valid
local table at every rational scan center. The table's mixing probabilities and
reported strategy coordinates are computable to any supplied precision. -/
theorem computedPrice_tables (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (acc : 0<e) (prec : 0<accuracy) :
    let g := experimentGrid n m η ε δ e true
    let k := experimentGrid n m η ε δ e false
    let price := computedPrice n m η ε δ e accuracy
    ∀ o : Cell n m→ℚ, ∃ T : g.Tree n m,
      fitsCenter g k (experimentGrid_valid yp ep dp acc true) (experimentGrid_valid yp ep dp acc false) T
        (fun i => (o i:ℝ)) price (boxRadius n m η ε δ e) ((2*e:ℚ):ℝ) ∧
      ∀ j i, |(fixedCenterDigits g k o price (boxRadius n m η ε δ e) (2*e) j i:ℝ)-coordinates T i|≤(2:ℝ)⁻¹^j := by
  let b := profileBracket n m η ε δ e accuracy
  obtain ⟨_,ub,_,fin⟩ := profileBracket_correct (n:=n) (m:=m) yp ep dp di acc prec
  change _≤(b.2:ℝ) at ub
  have bn : 0≤b.2 := Rat.cast_nonneg.mp (ENNReal.toReal_nonneg.trans ub)
  apply fixedCenterDigits_above_profile (n:=n) (m:=m) _ _ (experimentGrid_valid yp ep dp acc true)
    (experimentGrid_valid yp ep dp acc false) (boxRadius n m η ε δ e) (2*e) b.2 _ (by positivity)
    (experimentGrid_confidence yp ep dp acc false) bn (lt_add_of_pos_right _ prec)
  rw [profile_calibrated]
  simpa only [ENNReal.ofReal_toReal fin] using ENNReal.ofReal_le_ofReal ub

end GameUniqueness.EquilibriumCertificates.OrderedRing

