import MatrixGames.EquilibriumCertificates.AdaptiveGaussianLikelihood

/-! # Quadratic score of an adaptive Gaussian record -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 850000

variable {n m : ℕ} {ι : Type*} [DecidableEq ι]
theorem measurable_record_score (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι)
    (t : ℕ) (i : ι) : Measurable (fun x => recordSum (gaussianRecord P A ch t x) i) := by
  classical
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let a := fun x => P.cell t (pastPrefix t x)
    have am : Measurable a := (P.cell_m t).comp (measurable_pastPrefix t)
    have be : MeasurableSet {x | i=ch (a x)} := am (Set.toFinite {b | i=ch b}).measurableSet
    have w := (measurable_of_countable (f := fun b : Cell n m => A b.1 b.2)).comp am
    have old := ih.comp (measurable_pastPrefix t)
    have y := (measurable_pi_apply t).comp (measurable_snd : Measurable (Prod.snd : Past → _))
    convert (old.add (y.sub w)).ite be old using 1
    funext x
    by_cases eq : i=ch (a x)
    · simp only [gaussianRecord,recordSum,Function.comp_apply,if_pos eq]
      change Function.update _ (ch (a x)) _ i = _
      rw [eq,Function.update_self]
    · simp only [gaussianRecord,recordSum,Function.comp_apply,if_neg eq]
      exact Function.update_of_ne eq _ _
    exact fun _ => inferInstance

private theorem addGaussian_square (a z : ℝ) :
    (∫⁻ y, ENNReal.ofReal ((z+(y-a))^2) ∂gaussianReal a 1) = ENNReal.ofReal (z^2) + 1 := by
  have hm : (gaussianReal a 1).map (fun x => x+(z-a)) = gaussianReal z 1 := by
    convert gaussianReal_map_add_const (μ:=a) (v:=1) (z-a) using 2
    ring
  have e := (translatedUnitGaussian_moments z).1
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal z 1) := Integrable.of_integral_ne_zero
    (e.trans_ne (by positivity))
  have H := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => sq_nonneg x))
  rw [e,ENNReal.ofReal_add (sq_nonneg _) zero_le_one,ENNReal.ofReal_one,← hm,
    lintegral_map (by fun_prop) (by fun_prop)] at H
  rw [H]
  apply lintegral_congr
  intro y
  rw [show z+(y-a) = y+(z-a) by ring]

variable [Fintype ι]

def scoreEnergy (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι)
    (t : ℕ) (x : Past) : ℝ≥0∞ := ∑ i, ENNReal.ofReal ((recordSum (gaussianRecord P A ch t x) i)^2)

theorem score_meas (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι) (t : ℕ) :
    Measurable (scoreEnergy P A ch t) :=
  Finset.measurable_sum _ (fun i _ => ENNReal.measurable_ofReal.comp ((measurable_record_score P A ch t i).pow_const 2))

private theorem score_step (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι)
    (t : ℕ) (x : Past) (hx : pastPrefix t x = x) :
    let a := P.cell t x
    (∫⁻ y, scoreEnergy P A ch (t+1) (appendObservation t x y) ∂gaussianReal (A a.1 a.2) 1) =
      scoreEnergy P A ch t x + 1 := by
  classical
  let a := P.cell t x
  let z := recordSum (gaussianRecord P A ch t x)
  let j := ch a
  let C := ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal ((z i)^2)
  have step (y : ℝ) : scoreEnergy P A ch (t+1) (appendObservation t x y) =
      ENNReal.ofReal ((z j+(y-A a.1 a.2))^2) + C := by
    unfold scoreEnergy
    have pre : pastPrefix t (appendObservation t x y) = x := by
      rw [← hx] at ⊢
      refine Prod.ext ?_ ?_
      · rfl
      · funext i
        by_cases h : i<t
        · simp [pastPrefix,appendObservation,h,Function.update_of_ne (Nat.ne_of_lt h)]
        · simp [pastPrefix,h]
    have last : (appendObservation t x y).2 t = y := by simp [appendObservation]
    simp only [gaussianRecord,pre,last,recordSum]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),add_comm]
    change ENNReal.ofReal ((Function.update z j (z j + (y-A a.1 a.2)) j)^2) +
      (∑ i ∈ Finset.univ.erase j, ENNReal.ofReal ((Function.update z j (z j+(y-A a.1 a.2)) i)^2)) = _
    rw [Function.update_self]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  change (∫⁻ y, scoreEnergy P A ch (t+1) (appendObservation t x y) ∂gaussianReal (A a.1 a.2) 1) =
    scoreEnergy P A ch t x+1
  simp_rw [step]
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,addGaussian_square]
  unfold scoreEnergy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  change ENNReal.ofReal ((z j)^2)+1+C = (C+ENNReal.ofReal ((z j)^2))+1
  rw [add_comm _ C,add_assoc]

/-- Every stage adds one unit to the expected sum of the squared channel
scores, regardless of which channel the predictable sampler selects. -/
theorem gaussianRecord_scoreEnergy (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (ch : Cell n m → ι) (t : ℕ) :
    (∫⁻ ω, scoreEnergy P A ch t (atStage P ω t) ∂law (gaussianCells A)) = (t:ℝ≥0∞) := by
  let E := gaussianCells A
  induction t with
  | zero => simp [scoreEnergy,gaussianRecord,recordSum]
  | succ t ih =>
    let U := (law E).map (fun ω => atStage P ω t)
    haveI : IsProbabilityMeasure U := isProbabilityMeasure_map (measurable_atStage P t).aemeasurable
    let g := fun x : Past => ∫⁻ y, scoreEnergy P A ch (t+1) (appendObservation t x y)
        ∂gaussianReal (A (P.cell t x).1 (P.cell t x).2) 1
    have ag : g =ᵐ[U] fun x => scoreEnergy P A ch t x + 1 := by
      have fixed : ∀ᵐ x ∂U, pastPrefix t x = x := by
        apply (ae_map_iff (μ:=law E) (p:=fun x => pastPrefix t x=x)
          (measurable_atStage P t).aemeasurable (measurableSet_eq_fun (measurable_pastPrefix t) measurable_id)).2
        exact ae_of_all _ (fun ω => stage_prefix P ω le_rfl)
      exact fixed.mono (fun x hx => score_step P A ch t x hx)
    rw [stage_lintegral P E t _ (score_meas P A ch (t+1))]
    change (∫⁻ x, g x ∂U) = _
    rw [lintegral_congr_ae ag,lintegral_add_right _ measurable_const,lintegral_const,
      measure_univ,mul_one,show (∫⁻ x, scoreEnergy P A ch t x ∂U) = (t:ℝ≥0∞) by
        rw [lintegral_map (score_meas P A ch t) (measurable_atStage P t)]; exact ih]
    simp

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
