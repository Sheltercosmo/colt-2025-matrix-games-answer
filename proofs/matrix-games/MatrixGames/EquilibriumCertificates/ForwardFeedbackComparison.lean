import MatrixGames.EquilibriumCertificates.BoundedPrefixDecision
import MatrixGames.EquilibriumCertificates.LatticeFeedbackChannel
import MatrixGames.EquilibriumCertificates.FiniteFeedbackRisk

/-! # Forward comparison from the original adaptive rule to a finite experiment

At every board, direct error increases by at most the finite table discrepancy.
At the reference board, the capped cost increases by the cap times this same
discrepancy plus the fallback price times the window-overflow probability.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function UniformSmoothing ObservationBins BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ} {A : Fin n→Fin m→ℝ} {η r h : ℝ}

def ledger (P : Rule n m) (W : Finset ℤ) (o : Cell n m→ℝ) (h : ℝ) (H : ℕ)
    (w : (Slots n m H→Option W) × WithinSeed n m H) :=
  lastRecord (compile P (gridReconstruction W o h H)) H w.2 w.1

def outside (W : Finset ℤ) (o : Cell n m→ℝ) (h : ℝ) : Set (JointInput n m H) :=
  {w | ∃ t : Slots n m H,index (o t.2) h (w.1 t) ∉ W}

theorem outside_m (W : Finset ℤ) (o : Cell n m→ℝ) (h : ℝ) : MeasurableSet (outside (H:=H) W o h) := by
  unfold outside
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun t => (((index_measurable _ _).comp ((measurable_pi_apply t).comp measurable_fst)) W.measurableSet).compl

private theorem compiled_ledger (P : Rule n m) (cap : before P H) (W : Finset ℤ)
    (o : Cell n m→ℝ) (h : ℝ) (w : JointInput n m H) :
    let out := ledger P W o h H (finiteInputs W o h w)
    let v := restore H (realInputs o h w)
    (out.1:ℝ≥0∞) ≤ count P v ∧
      (∀ x,out.2=some x → firstStop P out.1 v ∧ x=P.advice out.1 (atStage P v out.1)) ∧
      (out.2=none → w∈outside W o h) := by
  let v := restore H (realInputs o h w)
  let b := (finiteInputs W o h w).1
  have link := compile_path P (gridReconstruction W o h H) H w.2 v b rfl
    (fun t a y key => (retained_read W o h w t a y key).trans (by simp [v,restore,t.isLt]))
  refine ⟨link.1,link.2.1,fun no => ?_⟩
  rcases link.2.2 no with late|ov
  · exact False.elim ((not_le_of_gt (count_cap P cap v)) late)
  · obtain ⟨t,key⟩ := ov
    let i : Slots n m H := (t,P.cell t (atStage P v t))
    refine ⟨i,?_⟩
    change retained W (index (o i.2) h (w.1 i))=none at key
    intro mem; simp [retained,mem] at key

abbrev inputLaw (W : Finset ℤ) (o : Cell n m→ℝ) (r h : ℝ) (hr : 0<r) (H : ℕ)
    (E : CellLaws A (sqNN η)) :=
  (Measure.pi fun t : Slots n m H => symbolLaw (gridEncoder W o h r hr) E t.2).prod (withinLaw n m H h)

theorem forward_program (P : Rule n m) (cap : before P H) (Hpos : 0<H) (W : Finset ℤ)
    (o : Cell n m→ℝ) (hr : 0<r) (small : r<η) (hp : 0<h) (E : CellLaws A (sqNN η)) (ε : ℝ) (U : ℕ) :
    let d := (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*η)))
    let μ := inputLaw W o r h hr H E
    let X := ledger P W o h H
    μ (X ⁻¹' directBad A ε) ≤ law (admissibleCells E hr small) (error P A ε)+d ∧
    (∫⁻ w,(chargedTime U (X w):ℕ) ∂μ) ≤ expected P (admissibleCells E hr small)+H*d+
      U*jointLaw E r h H (outside W o h) := by
  let μ := jointLaw E r h H
  let X := ledger P W o h H
  let v := fun w : JointInput n m H => restore H (realInputs o h w)
  let G := outside (H:=H) W o h
  have money := prefix_comparison P cap Hpos (admissibleCells E hr small) ε _ (reconstructed_prefix_test E hr small hp o H)
  have fwd := finiteInputs_law W o H hp hr E
  have rec := realInputs_law o H hp hr E
  have xmeas : Measurable X := lastRecord_m _ H
  have clean := fwd.measure_preimage (xmeas (directBad_m A ε)).nullMeasurableSet
  have err := rec.measure_preimage ((restore_m H) (measurable_error P A ε)).nullMeasurableSet
  constructor
  · rw [←clean]
    apply le_trans (measure_mono _) (err.le.trans money.1)
    rintro w ⟨x,hx,bad⟩
    obtain ⟨first,same⟩ := (compiled_ledger P cap W o h w).2.1 x hx
    exact ⟨_,first,by simpa only [←same] using bad⟩
  · have mx : Measurable (fun w => (chargedTime U (X w):ℝ≥0∞)) := by
      let b := optionCases (measurable_snd : Measurable (Prod.snd : (ℕ×Option (Answer n m))→_))
        (f:=fun w => w.1+U) (l:=fun w _ => w.1) (measurable_fst.add measurable_const) (measurable_fst.comp measurable_fst)
      have m : Measurable (chargedTime (R:=Answer n m) U) := by
        convert b using 1; funext w; rcases w with ⟨t,(_|x)⟩ <;> simp [chargedTime]
      exact (measurable_of_countable (fun t : ℕ => (t:ℝ≥0∞))).comp (m.comp xmeas)
    have reco := rec.lintegral_comp ((measurable_count P).comp (restore_m H))
    have cost (w : JointInput n m H) :
        (chargedTime U (X (finiteInputs W o h w)) : ℝ≥0∞) ≤ count P (v w)+G.indicator (fun _ => (U:ℝ≥0∞)) w := by
      let s := X (finiteInputs W o h w)
      have ready := compiled_ledger P cap W o h w
      change ((s.1 + (if s.2.isNone then U else 0) : ℕ):ℝ≥0∞) ≤ _ 
      cases hx : s.2 with
      | none =>
        have ov : w∈G := ready.2.2 hx
        simp only [hx,Option.isNone_none,ite_true,Nat.cast_add,Set.indicator_of_mem ov]
        exact add_le_add_right ready.1 _
      | some x =>
        simp only [hx,Option.isNone_some,Bool.false_eq_true,ite_false,Nat.add_zero]
        exact ready.1.trans le_self_add
    calc
      _ = (∫⁻ w,(chargedTime U (X (finiteInputs W o h w)):ℕ) ∂μ) := (fwd.lintegral_comp mx).symm
      _ ≤ _ := lintegral_mono cost
      _ = (∫⁻ w,count P (v w) ∂μ)+U*μ G := by
        rw [lintegral_add_right _ (measurable_const.indicator (outside_m W o h)),lintegral_indicator (outside_m W o h)]
        simp [G]
      _ ≤ _ := add_le_add_right (reco.le.trans money.2) _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
