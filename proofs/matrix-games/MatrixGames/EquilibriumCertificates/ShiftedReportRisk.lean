import MatrixGames.EquilibriumCertificates.SmallSlackGaussianShift
import MatrixGames.EquilibriumCertificates.FootprintExtraction

/-!
# Gaussian shifts tested on the first reported pair

A single perturbation prior gives a lower bound after integrating over the
target observation record. The same returned pair supplies both the event of
small normalized slack and the event of failure under the perturbed matrix.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}
abbrev Shift (n m : ℕ) := (Fin n ⊕ Fin m) → ℝ

def smallSlack (A : Fin n → Fin m → ℝ) (ε a : ℝ) (x : Answer n m) : Prop :=
  Good A ε x.1 x.2 ∧
    ((∃ i, x.1 i < 1 ∧ rowSlack A ε x.1 x.2 i ≤ (1-x.1 i)*a/100) ∨
     (∃ j, x.2 j < 1 ∧ colSlack A ε x.1 x.2 j ≤ (1-x.2 j)*a/100))

theorem measurable_pair_valid {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Fin n → Fin m → ℝ} {p : Ω → Fin n → ℝ} {q : Ω → Fin m → ℝ}
    (hB : Measurable B) (hp : Measurable p) (hq : Measurable q) (ε : ℝ) :
    MeasurableSet {ω | Good (B ω) ε (p ω) (q ω)} := by
  simp only [Good, IsStrategy, setOf_and, setOf_forall]
  refine ((MeasurableSet.iInter fun i => measurableSet_le measurable_const (hp.eval (a:=i))).inter
    (show MeasurableSet {z | ∑ i, p z i = 1} from
      (show Measurable (fun z => ∑ i, p z i) by fun_prop) (measurableSet_singleton 1))).inter ?_
  refine (((MeasurableSet.iInter fun j => measurableSet_le measurable_const (hq.eval (a:=j))).inter
    (show MeasurableSet {z | ∑ j, q z j = 1} from
      (show Measurable (fun z => ∑ j, q z j) by fun_prop) (measurableSet_singleton 1)))).inter ?_
  unfold baseline rowPay colPay
  exact (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const)

theorem measurable_smallSlack (A : Fin n → Fin m → ℝ) (ε a : ℝ) :
    MeasurableSet {x : Answer n m | smallSlack A ε a x} := by
  simp only [smallSlack, setOf_and, setOf_or, setOf_exists]
  refine (measurable_pair_valid measurable_const measurable_fst measurable_snd ε).inter
    ((MeasurableSet.iUnion fun i => ?_).union (MeasurableSet.iUnion fun j => ?_))
  · unfold rowSlack baseline rowPay
    exact (measurableSet_lt (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) (by fun_prop))
  · unfold colSlack baseline rowPay colPay
    exact (measurableSet_lt (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) (by fun_prop))

/-- The mean, over shifted matrices, of the error probability evaluated on the
target's observation law detects small margins on the actual returned pair. -/
theorem shifted_reference_risk (P : Rule n m) (E : CellLaws A c) (ε : ℝ) {a : ℝ} (ha : 0<a) :
    ENNReal.ofReal (99/200) * law E (stoppedWith P (smallSlack A ε a)) ≤
      ∫⁻ z, law E (error P (rowColShift A a z) ε)
        ∂Measure.pi (fun _ : Fin n ⊕ Fin m => gaussianReal 0 1) := by
  let ν := Measure.pi (fun _ : Fin n ⊕ Fin m => gaussianReal 0 1)
  let μ := law E
  let G := stoppedWith P (smallSlack A ε a)
  let F := {w : Tape n m × Shift n m | w.1 ∈ error P (rowColShift A a w.2) ε}
  have mF : MeasurableSet F := by
    change MeasurableSet {w : Tape n m × Shift n m | ∃ t, firstStop P t w.1 ∧
      ¬Good (rowColShift A a w.2) ε (P.advice t (atStage P w.1 t)).1
        (P.advice t (atStage P w.1 t)).2}
    simp only [firstStop, setOf_exists, setOf_and, setOf_forall]
    apply MeasurableSet.iUnion; intro t
    have hst : MeasurableSet {w : Tape n m × Shift n m | stops P t w.1} :=
      measurable_fst (stops_measurable P t)
    have hm : Measurable (fun w : Tape n m × Shift n m => P.advice t (atStage P w.1 t)) :=
      ((P.advice_m t).comp (measurable_atStage P t)).comp measurable_fst
    exact (hst.inter (MeasurableSet.iInter fun j : Fin t => (measurable_fst (stops_measurable P j)).compl)).inter
      (measurable_pair_valid (B:=fun w : Tape n m × Shift n m => rowColShift A a w.2)
        (by unfold rowColShift; fun_prop) hm.fst hm.snd ε).compl
  have mG : MeasurableSet G := measurable_stoppedWith _ (measurable_smallSlack ..)
  have bound ω : G.indicator (fun _ => ENNReal.ofReal (99/200)) ω ≤ ν (Prod.mk ω ⁻¹' F) := by
    by_cases h : ω ∈ G
    · rw [indicator_of_mem h]
      obtain ⟨t, ht, hg, hh⟩ := h
      let x := P.advice t (atStage P ω t)
      have hx : 99/200 ≤ ν.real {z | ¬ Good (rowColShift A a z) ε x.1 x.2} := by
        rcases hh with ⟨i,hi,hs⟩|⟨j,hj,hs⟩
        · exact small_row_slack_invalidated A hg.1 hg.2.1 hi ha hs
        · exact small_col_slack_invalidated A hg.1 hg.2.1 hj ha hs
      have hν := ENNReal.ofReal_le_ofReal hx
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hν
      exact hν.trans (measure_mono fun z hz => ⟨t,ht,hz⟩)
    · simp [indicator_of_not_mem h]
  calc
    _ = ∫⁻ ω, G.indicator (fun _ => ENNReal.ofReal (99/200)) ω ∂μ := by
      rw [lintegral_indicator mG]; simp [μ,G]
    _ ≤ _ := lintegral_mono bound
    _ = μ.prod ν F := (Measure.prod_apply mF).symm
    _ = _ := Measure.prod_apply_symm mF

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
