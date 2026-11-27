import MatrixGames.EquilibriumCertificates.ScanSelectedRule

/-! # Statistical guarantees for a procedure chosen after sampling every cell -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Scan
open MeasureTheory ProbabilityTheory Set Function FiniteChannel
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ} [NeZero n] [NeZero m] {A : Fin n→Fin m→ℝ} {c : ℝ≥0}
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

theorem scan_expected (P : Labels n m→Rule n m) (cap : ∀ z,before (P z) H) (E : CellLaws A c) :
    expected (select P) E = (length n m:ℝ≥0∞)+∫⁻ x,expected (P (rounded x)) E ∂Measure.pi E.marginal := by
  let μ := Measure.pi E.marginal
  let ν := (Measure.pi fun t : Slots n m H => E.marginal t.2).prod seedLaw
  let f (w : Board n m×Prefix n m H) := count (P (rounded w.1)) (restore H w.2)
  letI (a : Cell n m) := E.probability a
  have mf : Measurable f :=
    (measurable_from_prod_countable (f:=fun z : Prefix n m H×Labels n m => count (P z.2) (restore H z.1))
      (fun i => (measurable_count (P i)).comp (restore_m H))).comp (measurable_snd.prodMk (rounded_m.comp measurable_fst))
  have prod := (split E H).lintegral_comp mf
  change (∫⁻ w,count (P (rounded (initial w))) (restore H (rawPrefix H (future w))) ∂law E) = _ at prod
  simp_rw [count_restore _ (cap _) _] at prod
  have term (x : Board n m) : (∫⁻ v,f (x,v) ∂ν)=expected (P (rounded x)) E := by
    have p := (rawPrefix_law E H).lintegral_comp ((measurable_count (P (rounded x))).comp (restore_m H))
    simpa only [f,Function.comp_apply,count_restore _ (cap _) _,ν,expected] using p.symm
  unfold expected; simp_rw [scan_count P cap]
  rw [lintegral_add_left measurable_const,prod,lintegral_prod _ mf.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]; apply congrArg
  exact lintegral_congr term

theorem scan_risk (P : Labels n m→Rule n m) (cap : ∀ z,before (P z) H) (E : CellLaws A c) (ε : ℝ) :
    law E (error (select P) A ε) = ∫⁻ x,law E (error (P (rounded x)) A ε) ∂Measure.pi E.marginal := by
  let S : Set (Board n m×Prefix n m H) := {w | restore H w.2∈error (P (rounded w.1)) A ε}
  have test : Measurable (fun w : Prefix n m H×Labels n m => restore H w.1∈error (P w.2) A ε) :=
    measurable_from_prod_countable (fun z => measurableSet_setOf.mp ((restore_m H) (measurable_error (P z) A ε)))
  have ms : MeasurableSet S := measurableSet_setOf.mpr (test.comp (measurable_snd.prodMk (rounded_m.comp measurable_fst)))
  have eq : (fun w : Tape n m => (initial w,rawPrefix H (future w))) ⁻¹' S=error (select P) A ε := by
    ext w; exact (error_restore _ (cap _) A ε (future w)).trans (scan_error P cap A ε w).symm
  letI (a : Cell n m) := E.probability a
  have lawEq := (split E H).measure_preimage ms.nullMeasurableSet
  rw [eq,Measure.prod_apply ms] at lawEq
  refine lawEq.trans (lintegral_congr (fun x => ?_))
  have localEq := (rawPrefix_law E H).measure_preimage ((restore_m H) (measurable_error (P (rounded x)) A ε)).nullMeasurableSet
  have setEq : rawPrefix H ⁻¹' (restore H ⁻¹' error (P (rounded x)) A ε) = error (P (rounded x)) A ε := by
    ext w; exact error_restore _ (cap _) A ε w
  rw [setEq] at localEq; exact localEq.symm

theorem scan_correct (P : Labels n m→Rule n m) (cap : ∀ z,before (P z) H) {ε δ : ℝ}
    (safe : ∀ z,globallyCorrect (P z) c ε δ) : globallyCorrect (select P) c ε δ := by
  intro B E
  letI (a : Cell n m) := E.probability a
  refine ⟨Filter.Eventually.of_forall (fun w => ?_),?_⟩
  · obtain ⟨t,_,st⟩ := cap (rounded (initial w)) (future w)
    exact ⟨_,(first_after P w st).1⟩
  · rw [scan_risk P cap]
    exact (lintegral_mono (fun x : Board n m => (safe (rounded x) B E).2)).trans_eq (by simp)

theorem scan_local_price (P : Labels n m→Rule n m) (cap : ∀ z,before (P z) H) (E : CellLaws A c)
    (G : Set (Board n m)) (Gm : MeasurableSet G) (u v : ℝ≥0∞)
    (near : ∀ x∈G,expected (P (rounded x)) E≤u) (far : ∀ x,expected (P (rounded x)) E≤v) :
    expected (select P) E ≤ (length n m:ℝ≥0∞)+u+v*(Measure.pi E.marginal Gᶜ) := by
  letI (a : Cell n m) := E.probability a
  have bound (x : Board n m) : expected (P (rounded x)) E≤u+Gᶜ.indicator (fun _ => v) x := by
    by_cases hx : x∈G
    · simpa [hx] using near x hx
    · simpa [hx] using (far x).trans (le_add_left le_rfl : v≤u+v)
  rw [scan_expected P cap E,add_assoc]
  apply add_le_add_left
  exact (lintegral_mono bound).trans_eq (by rw [lintegral_add_left measurable_const,lintegral_indicator Gm.compl]; simp)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Scan
