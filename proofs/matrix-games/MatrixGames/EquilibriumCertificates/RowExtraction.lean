import MatrixGames.EquilibriumCertificates.AugmentedRowRisk
import MatrixGames.EquilibriumCertificates.CleanRowRecords
import MatrixGames.EquilibriumCertificates.ExtractionCalibration

/-! # Ruling out expensive rows on the same first report -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set Augmentation
open scoped ENNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

theorem clean_row_risk_upper (P : Rule n m) (A : Fin n → Fin m → ℝ) (f : Answer n m)
    (hf : IsStrategy f.1 ∧ IsStrategy f.2) {ε δ : ℝ} (correct : globallyCorrect P 1 ε δ)
    (H k : ℕ) {s a h L b : ℝ} (hs : 0<s) (ha : 0<a) (hh : 0<h) (hL : 0<L) (hδ : 0<δ)
    (allocation : log (2000/δ^3) ≤ (a/100)^2*s/32) (scale : 1≤h*(a/100)^2) :
    let t := H+capacity s n
    (law (gaussianCells A)).real {ω | atStage (savedRule P f H s) ω t ∈
      cleanRow P f H k s A ε a b h L (a/100)} * exp (-L/50) *
      posteriorRiskFloor h L b t (1000*t) (a/100) ≤ δ+(1/1000)*δ^3 := by
  apply augmented_row_risk P A f hf correct H hs (by positivity) hh hL hδ allocation scale
    _ (cleanRow_measurable _ _ _ _ _ _ _ _ _ _ _ _ hh)
  intro y (hy : CleanRow P f H k s A ε a b h L (a/100) y)
  refine ⟨hy.returned,hy.heavy.le,?_,hy.product,hy.channels,hy.scores,hy.baseline⟩
  intro i hi
  have R := hy.robust
  have m := lt_of_not_ge (fun h => R.2.2 ⟨R.1,Or.inl ⟨i,hi,h⟩⟩)
  linarith

/-- A data-selected, robust first answer cannot have unaffordable row precision
on more than the allowed mass of stopped records. -/
theorem no_expensive_row_report [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    (P : Rule n m) (A : Fin n → Fin m → ℝ) {ε δ T : ℝ} (correct : globallyCorrect P 1 ε δ)
    (hε : 0<ε) (hδ : 0<δ) (small : δ≤1/10) (ht : 0≤T)
    (bound : expected P (gaussianCells A) ≤ ENNReal.ofReal T) :
    ¬ 47/200 < (law (gaussianCells A)).real (returnedBy P ⌈200*T⌉₊ fun x =>
      robustReport A ε (extractionScale T δ) ⌈10000*T⌉₊ x ∧
      massFactor*T/log (1/δ) < rowMarginMass A ε x) := by
  intro heavy
  obtain ⟨hT,hn,_⟩ := gaussian_budget_dimensions correct hε hδ.le small ht bound
  let L := log (1/δ)
  let H := ⌈200*T⌉₊
  let k := ⌈10000*T⌉₊
  let s := augmentationFactor*T
  let h := priorFactor*T/L
  let b := massFactor*T/L
  let a := extractionScale T δ
  let r := a/100
  let t := H+capacity s n
  have lp : 1≤L := extraction_confidence_scale hδ small
  have lp' := zero_lt_one.trans_le lp
  have tp := zero_lt_one.trans_le hT
  have sp : 0<s := mul_pos augmentationFactor_pos tp
  have hp : 0<h := div_pos (mul_pos priorFactor_pos tp) lp'
  have ap : 0<a := Real.sqrt_pos.mpr (div_pos lp' (mul_pos (by norm_num) tp))
  have rp : 0<r := div_pos ap (by norm_num)
  obtain ⟨c2,_,scale,c3,floor⟩ := extraction_calibration hT hδ small n hn
  let f : Answer n m := ⟨Selector.p A,Selector.q A⟩
  have fvalid : IsStrategy f.1 ∧ IsStrategy f.2 := ⟨(Selector.optimal A).1.1,(Selector.optimal A).2.1⟩
  have c3' : 7*(t:ℝ)/h ≤ (9/1000)*(evidenceSlope*L) :=
    (div_le_iff₀ (mul_pos evidenceSlope_pos lp')).mp c3
  let event := {ω | atStage (savedRule P f H s) ω t ∈ cleanRow P f H k s A ε a b h L r}
  let μ := law (gaussianCells A)
  have pC : 22/100 < μ.real event := cleanRow_probability P f fvalid H k s A ε a b h L r δ
    sp hp lp rp.le hδ (by linarith) c2 c3' heavy
  have up := clean_row_risk_upper (b := b) P A f fvalid correct H k sp ap hp lp' hδ c2 scale
  change μ.real event * exp (-L/50) * posteriorRiskFloor h L b t (1000*t) r ≤ δ+1/1000*δ^3 at up
  have lo : (22/100)*(99/100)*exp (-(7/100)*L) ≤ δ+1/1000*δ^3 := by
    calc
      _ = (22/100)*exp (-L/50)*((99/100)*exp (-L/20)) := by
        rw [show -(7/100)*L = -L/50 + -L/20 by ring,exp_add]
        ring
      _ ≤ μ.real event*exp (-L/50)*((99/100)*exp (-L/20)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pC.le (exp_pos _).le) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left floor (mul_nonneg measureReal_nonneg (exp_pos _).le)).trans up
  exact (not_lt.mpr lo) (extraction_risk_contradiction hδ small)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
