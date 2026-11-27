import MatrixGames.EquilibriumCertificates.CappedPosteriorRisk
import MatrixGames.EquilibriumCertificates.TrimmedReportRisk
import MatrixGames.EquilibriumCertificates.PaddedGaussianReports

/-! # Posterior risk on one augmented row experiment -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped BigOperators ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

private theorem record_total {ι : Type*} [Fintype ι] [DecidableEq ι] (xs : List (ι × ℝ)) :
    ∑ i, recordCount xs i = xs.length := by
  induction xs with
  | nil => simp [recordCount]
  | cons hd xs ih =>
    obtain ⟨j,v⟩ := hd
    have eq (i : ι) : recordCount ((j,v)::xs) i = recordCount xs i + if i=j then 1 else 0 := by
      by_cases e : i=j
      · subst i; simp [recordCount]
      · simp [recordCount,e,Function.update_of_ne]
    simp only [eq, Finset.sum_add_distrib,ih]
    simp

omit [NeZero n] [NeZero m] in
theorem gaussianRecord_total (Q : Rule n m) (A : Fin n → Fin m → ℝ) (t : ℕ) (y : Past) :
    (∑ i, (recordCount (gaussianRecord Q A Prod.fst t y) i:ℝ)) = t := by
  rw [← Nat.cast_sum, record_total]
  congr 1
  induction t generalizing y with
  | zero => rfl
  | succ t ih => simp [gaussianRecord,ih]

theorem augmented_row_risk (P : Rule n m) (A : Fin n → Fin m → ℝ) (f : Answer n m)
    (hf : IsStrategy f.1 ∧ IsStrategy f.2) {ε δ : ℝ} (correct : globallyCorrect P 1 ε δ)
    (H : ℕ) {s r h L b : ℝ} (hs : 0<s) (hr : 0<r) (hh : 0<h) (hL : 0<L) (hδ : 0<δ)
    (allocation : Real.log (2000/δ^3) ≤ r^2*s/32) (scale : 1≤h*r^2)
    (G : Set Past) (meas : MeasurableSet G)
    (good : ∀ y∈G,
      let x := savedPair P f H y
      let t := H+capacity s n
      let xs := gaussianRecord (savedRule P f H s) A Prod.fst t y
      genuine P H y ∧ b ≤ rowMarginMass A ε x ∧
      (∀ i, x.1 i<1 → r*(1-x.1 i) ≤ rowSlack A ε x.1 x.2 i) ∧
      exp (-L/50) ≤ (∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i)) ∧
      (∀ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i) ≤ exp (L/50)) ∧
      (∑ i, (recordSum xs i)^2) ≤ 1000*t ∧ |savedEstimate P f H s (fun i => A i 0) y| ≤ r/4) :
    let t := H+capacity s n
    (law (gaussianCells A)).real {ω | atStage (savedRule P f H s) ω t ∈ G} *
      exp (-L/50) * posteriorRiskFloor h L b t (1000*t) r ≤ δ+(1/1000)*δ^3 := by
  let Q := savedRule P f H s
  let t := H+capacity s n
  let x := savedPair P f H
  let exc := {z : (Fin n → ℝ) × Past | r < ∑ i, (x z.2).1 i * z.1 i}
  have xm := measurable_savedPair P f H
  have em : MeasurableSet exc := by
    apply measurableSet_lt measurable_const
    apply Finset.measurable_sum
    intro i _
    exact (((measurable_pi_apply i).comp (measurable_fst.comp (xm.comp measurable_snd))).mul
      ((measurable_pi_apply i).comp measurable_fst))
  let R := posteriorRiskFloor h L b t (1000*t) r
  let u := (1/1000:ℝ)*δ^3
  have un : 0 ≤ u := by dsimp [u]; positivity
  have econ y (hy : y∈G) : ENNReal.ofReal (exp (-L/50)) ≤ gaussianRecordEvidence Q A Prod.fst h t y :=
    ENNReal.ofReal_le_ofReal (good y hy).2.2.2.1
  have post y (hy : y∈G) :
      ENNReal.ofReal R ≤ recordPosterior h (gaussianRecord Q A Prod.fst t y)
          {θ | ¬Good (shiftedBoard A Prod.fst θ) ε (x y).1 (x y).2} +
        recordPosterior h (gaussianRecord Q A Prod.fst t y) {θ | (θ,y) ∈ exc} := by
    let xs := gaussianRecord Q A Prod.fst t y
    have si := validatedReport_strategies P f hf H (pastPrefix H y)
    obtain ⟨_,mass,margin,_,loc,energy,_⟩ := good y hy
    have risk := trimmed_row_report_risk A ε (x y) si.1 si.2 xs hr hh hL mass margin scale
      (gaussianRecord_total Q A t y).le energy loc
    haveI (i : Fin n) : IsProbabilityMeasure (rowPosterior h (recordCount xs i) (recordSum xs i)) :=
      rowPosterior_probability hh _ _ (no_data_zero_sum xs i)
    haveI : IsProbabilityMeasure (recordPosterior h xs) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun i => rowPosterior h (recordCount xs i) (recordSum xs i))))
    have e := ENNReal.ofReal_le_ofReal risk
    rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal, ofReal_measureReal] at e
    exact e
  have except : (∫⁻ θ, law (gaussianCells (shiftedBoard A Prod.fst θ))
      {ω | (θ,atStage Q ω t)∈exc ∧ atStage Q ω t∈G}
      ∂Measure.pi fun _ : Fin n => gaussianShiftPrior h) ≤ ENNReal.ofReal u := by
    haveI := gaussianShiftPrior_probability h hh
    refine (lintegral_mono (g:=fun _ => ENNReal.ofReal u) (fun θ => ?_)).trans_eq (by simp)
    refine (measure_mono ?_).trans (padded_baseline_exception P f hf H A θ hs hr.le hδ allocation)
    intro ω e
    exact ⟨(good _ e.2).2.2.2.2.2.2,e.1⟩
  have upper := saved_report_posterior_risk P Q A Prod.fst h hh H t (Nat.le_add_right _ _) (fun ω =>
      augmented_stage P H s _ _ ω H le_rfl) f correct G meas (fun y hy => (good y hy).1)
      exc em econ post except
  by_cases rn : 0 ≤ R
  · have re := ENNReal.toReal_mono (by finiteness) upper
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal rn,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ.le,ENNReal.toReal_ofReal un] at re
    exact re
  · have pn : 0 ≤ (law (gaussianCells A)).real {ω | atStage Q ω t ∈ G} * exp (-L/50) :=
      mul_nonneg measureReal_nonneg (exp_pos _).le
    exact (mul_nonpos_of_nonneg_of_nonpos pn (le_of_not_ge rn)).trans (add_nonneg hδ.le un)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
