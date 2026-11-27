import MatrixGames.EquilibriumCertificates.AdaptiveGaussianLikelihood
import MatrixGames.EquilibriumCertificates.CappedReports
import MatrixGames.EquilibriumCertificates.GatedSampling
import MatrixGames.EquilibriumCertificates.GaussianProjection

/-! # Comparing a capped recommendation under two Gaussian alternatives

The first report and the empirical design can both be read at a deterministic
horizon, even when the learner has stopped earlier. Tilting in the opposite
direction controls the fluctuation of the log likelihood on this same record.
This yields exponential tails without a union bound over stopping times. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set MatrixGames.EquilibriumCertificates
open scoped BigOperators ENNReal
noncomputable section
variable {n m : ℕ}

def shiftOf (A B : Fin n → Fin m → ℝ) (i : Cell n m) := B i.1 i.2-A i.1 i.2

def recordDrift {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℝ) (xs : List (I × ℝ)) : ℝ := ∑ i, (recordCount xs i:ℝ)*(u i)^2/2

private theorem likelihood_exp {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℝ) (xs : List (I × ℝ)) :
    recordLikelihood u xs = exp ((∑ i, u i*recordSum xs i)-recordDrift u xs) := by
  rw [recordLikelihood_factorizes,← Real.exp_sum,Finset.sum_sub_distrib]
  rfl

theorem tilt_dichotomy {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℝ) (xs : List (I × ℝ)) {d s a : ℝ} (ha : 0≤a)
    (hd : recordDrift u xs ≤ d) :
    exp (-(d+s)) ≤ recordLikelihood u xs ∨
      exp (a*s-a^2*d) ≤ recordLikelihood (fun i => -a*u i) xs := by
  let S := ∑ i, u i*recordSum xs i
  by_cases h : -s≤S
  · left
    rw [likelihood_exp,exp_le_exp]
    change _ ≤ S-recordDrift u xs
    linarith
  · right
    rw [likelihood_exp,exp_le_exp]
    have score : (∑ i, -a*u i*recordSum xs i) = -a*S := by simp [S,Finset.mul_sum,mul_assoc]
    have energy : recordDrift (fun i => -a*u i) xs = a^2*recordDrift u xs := by
      unfold recordDrift
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [score,energy]
    nlinarith [mul_nonneg ha (show 0≤-s-S by linarith),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hd)]

def cappedDensity (P : Rule n m) (A : Fin n → Fin m → ℝ) (u : Cell n m → ℝ)
    (t : ℕ) (h : Past) : ℝ := recordLikelihood u (gaussianRecord P A id t h)

private theorem measurable_density (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (u : Cell n m → ℝ) (t : ℕ) : Measurable (cappedDensity P A u t) :=
  (record_joint P A id t).comp (measurable_const.prodMk measurable_id)

/-- An event on which the likelihood ratio exceeds a specified threshold can
be charged to its probability in the shifted experiment. -/
theorem capped_density_comparison (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (u : Cell n m → ℝ) (t : ℕ) (S : Set Past) (mS : MeasurableSet S) (v : ℝ) :
    law (gaussianCells A) {ω | atStage P ω t∈S ∧ exp (-v)≤cappedDensity P A u t (atStage P ω t)} ≤
      ENNReal.ofReal (exp v)*law (gaussianCells (shiftedBoard A id u)) {ω | atStage P ω t∈S} := by
  let flag := S.indicator (fun _ => (1:ℝ≥0∞))
  have mf : Measurable flag := measurable_const.indicator mS
  let E := {ω : Tape n m | atStage P ω t∈S ∧ exp (-v)≤cappedDensity P A u t (atStage P ω t)}
  have mE : MeasurableSet E := ((measurable_atStage P t) mS).inter
    (measurableSet_le measurable_const ((measurable_density P A u t).comp (measurable_atStage P t)))
  have eqS (B : Fin n → Fin m → ℝ) :
      (∫⁻ ω, flag (atStage P ω t) ∂law (gaussianCells B)) =
        law (gaussianCells B) {ω | atStage P ω t∈S} := by
    change (∫⁻ ω, (S.indicator (fun _ => (1:ℝ≥0∞))) (atStage P ω t) ∂_) = _
    rw [show (fun ω => (S.indicator (fun _ => (1:ℝ≥0∞))) (atStage P ω t)) =
        ((fun ω => atStage P ω t) ⁻¹' S).indicator (fun _ => 1) from rfl]
    rw [lintegral_indicator ((measurable_atStage P t) mS)]
    simp <;> rfl
  have changeLaw := gaussian_stage_change P A id u t flag mf
  rw [←eqS,changeLaw,←lintegral_const_mul] 
  · calc
      _ = ∫⁻ ω, E.indicator (fun _ => (1:ℝ≥0∞)) ω ∂law (gaussianCells A) := by
        rw [lintegral_indicator mE]; simp [E]
      _ ≤ _ := lintegral_mono fun ω => by
        by_cases he : ω∈E
        · rw [indicator_of_mem he,show flag (atStage P ω t)=1 from indicator_of_mem he.1 _,mul_one]
          have lower := mul_le_mul_left' (ENNReal.ofReal_le_ofReal he.2) (ENNReal.ofReal (exp v))
          rw [←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,add_neg_cancel,exp_zero,ENNReal.ofReal_one] at lower
          exact lower
        · rw [indicator_of_not_mem he]; exact zero_le _
  · exact (ENNReal.measurable_ofReal.comp ((measurable_density P A u t).comp
      (measurable_atStage P t))).mul (mf.comp (measurable_atStage P t))

/-- A cheap alternative that invalidates the first returned pair makes a short
return rare. The two terms come from the alternative and an opposite tilt. -/
theorem cheap_invalid_return {P : Rule n m} {ε δ : ℝ} (correct : globallyCorrect P 1 ε δ)
    (A B : Fin n → Fin m → ℝ) (t : ℕ) (d s a : ℝ) (ha : 0≤a) :
    let z := cappedReport P (0,0) t
    let u := shiftOf A B
    law (gaussianCells A) {ω | let h := atStage P ω t
      seenStop P (t+1) h ∧ ¬Good B ε (z h).1 (z h).2 ∧
        recordDrift u (gaussianRecord P A id t h)≤d} ≤
      ENNReal.ofReal (exp (d+s))*ENNReal.ofReal δ + ENNReal.ofReal (exp (a^2*d-a*s)) := by
  classical
  let z := cappedReport P (0,0) t
  let u := shiftOf A B
  let v := fun i => -a*u i
  let U : Set Past := {h | seenStop P (t+1) h ∧ ¬Good B ε (z h).1 (z h).2}
  have mz := measurable_cappedReport P (0,0) t
  have mU : MeasurableSet U := (seenStop_measurable P _).inter
    (measurable_good B ε (measurable_fst.comp mz) (measurable_snd.comp mz)).compl
  have alt : shiftedBoard A id u = B := by funext i j; simp [shiftedBoard,u,shiftOf]
  have err : law (gaussianCells B) {ω | atStage P ω t∈U} ≤ ENNReal.ofReal δ := by
    apply le_trans (measure_mono ?_) (correct B (gaussianCells B)).2
    rintro ω ⟨yes,no⟩
    obtain ⟨k,hk,first⟩ := (cappedReturn_iff P ω t).mp yes
    exact ⟨k,first,fun good => no (by
      dsimp only [z]; rw [cappedReport_firstStop P (0,0) ω first hk]; exact good)⟩
  have l := capped_density_comparison P A u t U mU (d+s)
  rw [alt] at l
  have r := capped_density_comparison P A v t univ MeasurableSet.univ (a^2*d-a*s)
  simp only [mem_univ,setOf_true,measure_univ,mul_one,true_and] at r
  refine (measure_mono (t := {ω | atStage P ω t∈U ∧ exp (-(d+s))≤cappedDensity P A u t (atStage P ω t)} ∪
    {ω | exp (-(a^2*d-a*s))≤cappedDensity P A v t (atStage P ω t)}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (l.trans (mul_le_mul_left' err _)) r))
  rintro ω ⟨yes,no,cost⟩
  rcases tilt_dichotomy u _ ha (s:=s) cost with left|right
  · exact Or.inl ⟨⟨yes,no⟩,left⟩
  · apply Or.inr
    rw [show -(a^2*d-a*s)=a*s-a^2*d by ring]
    exact right

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
