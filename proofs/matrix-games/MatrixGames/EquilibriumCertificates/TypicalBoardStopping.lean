import MatrixGames.EquilibriumCertificates.SharpExpectedLower
import MatrixGames.EquilibriumCertificates.StrategyEnergy
import MatrixGames.EquilibriumCertificates.ShiftedReportRisk

/-! # A fixed-cap success bound forces a large conditional expected cost

A rule whose expected count is less than half a deterministic cap must
return early with appreciable probability. Uniform correctness then gives
an appreciable conditional probability of column security on that board.
Integration over the board prior quantifies the probability of exceptional
boards with a small conditional expected count. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

def secureReport (P : Rule n m) (f : Answer n m) (t : ℕ) (A : Fin n→Fin m→ℝ) (ε : ℝ)
    (h : Past) := ∀ i, rowPay A (validatedReport P f t h).2 i ≤ Selector.v A + 2*ε

theorem cheap_forces_security (P : Rule n m) {c : ℝ≥0} {ε δ : ℝ} (ok : globallyCorrect P c ε δ)
    (small : δ≤1/10) (f : Answer n m) (t : ℕ) (A : Fin n→Fin m→ℝ) (E : CellLaws A c)
    (cheap : expected P E < ENNReal.ofReal ((t:ℝ)/2)) :
    ENNReal.ofReal (1/4:ℝ) ≤ law E {ω | secureReport P f t A ε (atStage P ω t)} := by
  by_contra! low
  have sub : earlyReturn P t⊆error P A ε ∪ {ω | secureReport P f t A ε (atStage P ω t)} := by
    rintro ω ⟨u,hu,stop⟩
    by_cases g : Good A ε (P.advice u (atStage P ω u)).1 (P.advice u (atStage P ω u)).2
    · right
      change ∀ i,rowPay A (validatedReport P f t (atStage P ω t)).2 i≤Selector.v A +2*ε
      rw [validatedReport_good_firstStop P f ω stop hu g]
      exact (security_of_good g).2.2
    · left; exact ⟨u,stop,g⟩
  have early : law E (earlyReturn P t) ≤ ENNReal.ofReal (1/2:ℝ) := calc
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add ((ok A E).2.trans (ENNReal.ofReal_le_ofReal small)) low.le
    _ ≤ ENNReal.ofReal (1/2:ℝ) := by rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]; apply ENNReal.ofReal_le_ofReal; norm_num
  have lb := early_expected P E t (show (0:ℝ)≤1/2 by norm_num) early
  rw [show (t:ℝ)*(1-1/2)=(t:ℝ)/2 by ring] at lb
  exact (not_lt_of_ge lb) cheap

omit [Nonempty (Fin n)] [Nonempty (Fin m)] in
theorem joint_secure_measurable {Ω : Type*} [MeasurableSpace Ω] (P : Rule n m) (f : Answer n m)
    (t : ℕ) (ε : ℝ) (B : Ω→Fin n→Fin m→ℝ) (h : Ω→Past) (bm : Measurable B) (hm : Measurable h) :
    MeasurableSet {ω | secureReport P f t (B ω) ε (h ω)} := by
  have q := ((measurable_validatedReport P f t).comp hm).snd
  unfold secureReport
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_le
  · unfold rowPay
    exact Finset.measurable_sum _ fun j _ => ((bm.eval (a:=i)).eval (a:=j)).mul (q.eval (a:=j))
  · exact (Selector.measurable_v.comp bm).add_const _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Nonempty (Fin n)] [Nonempty (Fin m)] [Fintype ι] [DecidableEq ι] in
/-- Measurable dependence of the genuine capped secure-report probability on
the physical board, for an arbitrary adaptive rule and positive noise scale. -/
theorem measurable_capped_security (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι)
    (η : ℝ) (ε : ℝ) (f : Answer n m) (t : ℕ) :
    Measurable (fun θ : ι→ℝ => let B := shiftedBoard A ch θ
      law (scaledCells η (gaussianCells B)) {ω | secureReport P f t (scaleBoard η B) ε (atStage P ω t)}) := by
  classical
  let Q := scaledRule η P
  let S := {p : (ι→ℝ)×Past | secureReport P f t (scaleBoard η (shiftedBoard A ch p.1)) ε (scalePast η p.2)}
  have ms : MeasurableSet S := joint_secure_measurable P f t ε _ _ (by unfold scaleBoard shiftedBoard; fun_prop)
    ((measurable_scalePast η).comp measurable_snd)
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have mg : Measurable g := measurable_const.indicator ms
  have pair : Measurable (fun p : (ι→ℝ)×Tape n m => (p.1,atStage Q p.2 t)) :=
    measurable_fst.prodMk ((measurable_atStage Q t).comp measurable_snd)
  have joint : Measurable (fun p : (ι→ℝ)×Tape n m => ENNReal.ofReal
      (recordLikelihood p.1 (gaussianRecord Q A ch t (atStage Q p.2 t))) * g (p.1,atStage Q p.2 t)) :=
    (ENNReal.measurable_ofReal.comp ((record_joint Q A ch t).comp pair)).mul (mg.comp pair)
  convert joint.lintegral_prod_right' (ν:=law (gaussianCells A)) using 1
  funext θ
  symm
  have mθ : Measurable (fun h : Past => g (θ,h)) := mg.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [←gaussian_stage_change Q A ch θ t _ mθ]
  let B := shiftedBoard A ch θ
  let U := {ω : Tape n m | secureReport P f t (scaleBoard η B) ε (atStage P ω t)}
  have um : MeasurableSet U := joint_secure_measurable P f t ε _ _ measurable_const (measurable_atStage P t)
  rw [←scaled_law,Measure.map_apply (measurable_scaleTape η) um]
  have geq : (fun ω => g (θ,atStage Q ω t))=
      ((scaleTape η) ⁻¹' U).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext ω
    change (if (θ,atStage Q ω t) ∈ S then 1 else 0)=_
    by_cases inS : (θ,atStage Q ω t)∈S
    · have ins : scaleTape η ω ∈ U := by
        change secureReport P f t _ ε (scalePast η (atStage Q ω t)) at inS
        rwa [scaled_stage] at inS
      simp [inS,ins]
    · have outside : scaleTape η ω ∉ U := by
        change ¬secureReport P f t _ ε (scalePast η (atStage Q ω t)) at inS
        rwa [scaled_stage] at inS
      simp [inS,outside]
  rw [geq]
  exact lintegral_indicator_one ((measurable_scaleTape η) um)

omit [Fintype ι] [DecidableEq ι] in
/-- The prior mass of boards with inexpensive conditional expected runtime is
at most four times the joint secure-report probability under the cap. -/
theorem typical_cost_from_capped_security (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι)
    (η ε δ : ℝ) (small : δ≤1/10) (ok : globallyCorrect P (BlockContrast.sqNN η*1) ε δ)
    (f : Answer n m) (t : ℕ) (ν : Measure (ι→ℝ)) :
    ENNReal.ofReal (1/4:ℝ)*ν {θ | expected P (scaledCells η (gaussianCells (shiftedBoard A ch θ)))<
        ENNReal.ofReal ((t:ℝ)/2)} ≤
      ∫⁻ θ, let B := shiftedBoard A ch θ
        law (scaledCells η (gaussianCells B)) {ω | secureReport P f t (scaleBoard η B) ε (atStage P ω t)} ∂ν := by
  let b := fun θ : ι→ℝ => let B := shiftedBoard A ch θ
    law (scaledCells η (gaussianCells B)) {ω | secureReport P f t (scaleBoard η B) ε (atStage P ω t)}
  have sub : {θ | expected P (scaledCells η (gaussianCells (shiftedBoard A ch θ)))<
        ENNReal.ofReal ((t:ℝ)/2)} ⊆ {θ | ENNReal.ofReal (1/4:ℝ)≤b θ} :=
    fun _ cheap => cheap_forces_security P ok small f t _ _ cheap
  exact (mul_le_mul_left' (measure_mono sub) _).trans (mul_meas_ge_le_lintegral
    (measurable_capped_security P A ch η ε f t) _)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
