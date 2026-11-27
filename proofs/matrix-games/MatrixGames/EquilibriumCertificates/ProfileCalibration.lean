import MatrixGames.EquilibriumCertificates.LocalWindowBudget
import MatrixGames.EquilibriumCertificates.ComputedOraclePlan

/-! # Rational parameters of the competitive local profile -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open MeasureTheory Set FiniteChannel BlockContrast OracleBudget
open scoped NNReal ENNReal
variable {n m : ℕ} {η ε δ a : ℚ}

def baseCost (n m : ℕ) (η ε δ : ℚ) := sweepCost n m η ε (δ/2)
def ratioCeiling (n m : ℕ) (η ε δ : ℚ) : ℚ := baseCost n m η ε δ/floorBound n m δ
def tolerance (n m : ℕ) (η ε δ a : ℚ) : ℚ := a*floorBound n m δ/(100*(1+ratioCeiling n m η ε δ))
def scanRadius (g : Plan) (n m : ℕ) (η e : ℚ) :=
  radiusBins η 0 1 e (g.horizon+sweepLength n m g.backup) (n*m)
def padding (g : Plan) (n m : ℕ) (η e : ℚ) := ⌈((scanRadius g n m η e:ℚ)+1)/g.h⌉₊

theorem tolerance_pos [Nontrivial (Fin n)] (dp : δ<1) (ap : 0<a) : 0<tolerance n m η ε δ a := by
  have pos := floor_positive n m dp
  unfold tolerance ratioCeiling; positivity

theorem scan_constants (g : Plan) {e : ℚ} (yp : 0<η) (ep : 0<e) (hp : 0<g.h) :
    let C := g.horizon+sweepLength n m g.backup
    let s := scanRadius g n m η e
    (s:ℝ)+1≤(padding g n m η e:ℝ)*(g.h:ℝ) ∧
      (C:ℝ)*(n*m:ℕ)*(2*Real.exp (-(s:ℝ)^2/(2*(η:ℝ)^2)))≤(e:ℝ) := by
  dsimp only
  constructor
  · have h := (div_le_iff₀ hp).mp (Nat.le_ceil (((scanRadius g n m η e:ℚ)+1)/g.h))
    change (scanRadius g n m η e:ℝ)+1≤(⌈((scanRadius g n m η e:ℚ)+1)/g.h⌉₊:ℝ)*(g.h:ℝ)
    exact_mod_cast h
  · simpa [scanRadius] using
      window_spec (r:=0) (h:=1) ep (by norm_num) yp (g.horizon+sweepLength n m g.backup) (n*m)

theorem loss_ratios {t u a : ℝ} (tp : 0<t) (un : 0≤u) (ap : 0<a) (small : a≤1)
    {e : ℝ} (scale : e=a*t/(100*(1+u/t))) :
    0<e ∧ 3*e/t≤3*a ∧ ∀ f, f≤u/t+3*a → ((f+a)*5*e+3*e)/t≤a := by
  let r := u/t
  have rn : 0≤r := div_nonneg un tp.le
  have scale' : e*(100*(1+r))=a*t := (eq_div_iff (by positivity : 100*(1+r)≠0)).mp scale
  have ep : 0<e := by rw [scale]; positivity
  refine ⟨ep,(div_le_iff₀ tp).mpr ?_,fun f hf => (div_le_iff₀ tp).mpr ?_⟩
  · nlinarith [mul_nonneg ep.le rn]
  · change f≤r+3*a at hf
    have base : (f+a)*5*e≤(r+4)*5*e := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : f+a≤r+4) (by norm_num)) ep.le
    nlinarith [mul_nonneg rn ep.le]

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
