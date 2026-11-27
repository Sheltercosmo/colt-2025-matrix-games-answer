import MatrixGames.EquilibriumCertificates.ComputedAdaptationLearner
import MatrixGames.EquilibriumCertificates.ComputingPointwiseQueryCost

/-! # A rational query budget for the same learner on every named matrix -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.LocalProfile AdaptiveExperiment.FiniteChannel BlockContrast
open scoped NNReal ENNReal
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
variable {η ε δ a ρ : ℚ}

/-- Evaluate after the learner has been specified. It never reads this matrix input while running. -/
def commonCostBounds (read : ℕ → Fin n → Fin m → ℚ) (η ε δ a ρ : ℚ) : ℚ×ℚ :=
  let b := realCostInterval read η ε δ ρ
  let f := (adaptationBracket n m η ε δ a ρ).2
  let factor := f + ((n*m:ℕ):ℚ)/floorBound n m δ + 2*a
  (b.1, factor*b.2)

/-- The same globally correct rule obeys the computed upper budget under every admissible
noise law. Its worst expected cost at the named matrix also obeys the lower bound. -/
theorem commonCostBounds_correct {A : Fin n → Fin m → ℝ} (input : CauchyBoard A)
    (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (ap : 0<a) (sm : a≤1) (prec : 0<ρ) :
    let P := adaptationLearner n m yp ep dp di ap
    let c := sqNN (η:ℝ)
    let b := commonCostBounds input.read η ε δ a ρ
    globallyCorrect P c ε δ ∧
      ENNReal.ofReal (b.1:ℝ) ≤ ⨆ E : CellLaws A c, expected P E ∧
      ∀ E : CellLaws A c, expected P E ≤ ENNReal.ofReal (b.2:ℝ) := by
  let P := adaptationLearner n m yp ep dp di ap
  let c := sqNN (η:ℝ)
  let T := pointwise A c (ε:ℝ) (δ:ℝ)
  let F := adaptationProfile n m yp ep dp di ap
  let b := realCostInterval input.read η ε δ ρ
  let f := (adaptationBracket n m η ε δ a ρ).2
  let d : ℚ := ((n*m:ℕ):ℚ)/floorBound n m δ+2*a
  obtain ⟨ok,ratio⟩ := adaptationLearner_correct (n:=n) (m:=m) yp ep dp di ap sm
  obtain ⟨_,upper,_,ff⟩ := adaptationBracket_correct (n:=n) (m:=m) yp ep dp di ap prec
  obtain ⟨tl,tu,_,tf⟩ := real_cost_interval input yp ep dp prec
  change F≠⊤ at ff
  change T≠⊤ at tf
  have pos : 0<(floorBound n m δ:ℝ) := Rat.cast_pos.mpr (floor_positive n m di)
  have nz : T≠0 := ((ENNReal.ofReal_pos.mpr pos).trans_le (floor_pointwise A c ε dp.le di.le)).ne'
  have dn : 0≤(d:ℝ) := by
    have dp' : 0≤d := add_nonneg (div_nonneg (Nat.cast_nonneg _) (floor_positive n m di).le) (by positivity)
    exact Rat.cast_nonneg.mpr dp'
  have fn : 0≤(f:ℝ) := ENNReal.toReal_nonneg.trans upper
  have ub : ruleRatio P c ε δ ≤ ENNReal.ofReal ((f+d:ℚ):ℝ) := by
    have far : F≤ENNReal.ofReal (f:ℝ) := by
      rw [← ENNReal.ofReal_toReal ff]; exact ENNReal.ofReal_le_ofReal upper
    have debt : (d:ℝ)=((n*m:ℕ):ℝ)/(floorBound n m δ:ℝ)+2*(a:ℝ) := by simp [d]
    change ruleRatio P c ε δ ≤ F+ENNReal.ofReal _ at ratio
    rw [←debt] at ratio
    rw [Rat.cast_add,ENNReal.ofReal_add fn dn]
    exact ratio.trans (add_le_add_right far _)
  have lo : ENNReal.ofReal (b.1:ℝ) ≤ T := by
    rw [← ENNReal.ofReal_toReal tf]; exact ENNReal.ofReal_le_ofReal tl
  have hi : T ≤ ENNReal.ofReal (b.2:ℝ) := by
    rw [← ENNReal.ofReal_toReal tf]; exact ENNReal.ofReal_le_ofReal tu
  refine ⟨ok,lo.trans (pointwise_le ok (fun E => le_iSup (fun E : CellLaws A c => expected P E) E)),?_⟩
  intro E
  have all := (ENNReal.div_le_iff nz tf).mp ((named_ratio_le P A c ε δ).trans ub)
  have one := (le_iSup (fun E : CellLaws A c => expected P E) E).trans (all.trans (mul_le_mul_left' hi _))
  change _ ≤ ENNReal.ofReal (((f+((n*m:ℕ):ℚ)/floorBound n m δ+2*a)*b.2:ℚ):ℝ)
  rw [add_assoc f, Rat.cast_mul, ENNReal.ofReal_mul (by change 0≤((f+d:ℚ):ℝ); rw [Rat.cast_add]; linarith)]
  exact one

end GameUniqueness.EquilibriumCertificates.OrderedRing
