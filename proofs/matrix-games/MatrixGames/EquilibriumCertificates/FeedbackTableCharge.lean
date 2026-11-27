import MatrixGames.EquilibriumCertificates.PublicFeedbackTable
import MatrixGames.EquilibriumCertificates.FiniteFeedbackMeasurability

/-! The finite public table preserves the direct program's expected charged observations. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Behavioral ReportLottery
open scoped BigOperators
noncomputable section
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {n m N H : ℕ}

def charged (U : ℝ) (v : ℕ × Option (Report n m)) :=
  (v.1:ℝ) + if v.2.isSome then 0 else U

def charge (T : Public (Cell n m) Y n m N H) (b : Slots n m H → Option Y) (ε U : ℝ) :=
  (∑ k : Fin (H+1), (k.val:ℝ) * probability (extend H b) (.metadata (fun t _ => decide (t=k.val))) ε T 0) +
    U * probability (extend H b) (.metadata (fun _ direct => !direct)) ε T 0

theorem charge_of_metadata (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : ProbabilityMeasure Ω)
    (T : Public (Cell n m) Y n m N H) (b : Slots n m H → Option Y) (ε U : ℝ)
    (md : ∀ v : ℕ→Bool→Bool, probability (extend H b) (.metadata v) ε T 0 =
      (μ:Measure Ω).real {z | test (.metadata v) ε (lastRecord P H z b).1 (lastRecord P H z b).2}) :
    charge T b ε U = ∫ z, charged U (lastRecord P H z b) ∂(μ:Measure Ω) := by
  classical
  let f (z : Ω) := lastRecord P H z b
  have fm : Measurable f := (lastRecord_m P H).comp (measurable_const.prodMk measurable_id)
  let A (k : Fin (H+1)) := {z : Ω | (f z).1=k.val}
  let B := {z : Ω | (f z).2.isSome=false}
  have am (k) : MeasurableSet (A k) := fm.fst (measurableSet_singleton k.val)
  have bm : MeasurableSet B := by
    have e : B={z | (Equiv.optionEquivSumPUnit.{0} (Report n m)) (f z).2 ∈ Sum.inr '' (Set.univ : Set PUnit)} := by
      ext z; cases eq : (f z).2 <;> simp [B,eq]
    rw [e]
    exact (optionMap_m.comp fm.snd) MeasurableSet.univ.inr_image
  have time (z) : (f z).1 ≤ H := (terminal_time P H z (extend H b) H
    (u:=(f z).1) (x:=(f z).2) (bounded_terminal P H z b)).1
  have c (z) : charged U (f z) =
      (∑ k : Fin (H+1), (A k).indicator (fun _ => (k.val:ℝ)) z) + B.indicator (fun _ => U) z := by
    let j : Fin (H+1) := ⟨(f z).1,by have := time z; omega⟩
    have ae (k : Fin (H+1)) : (A k).indicator (fun _ => (k.val:ℝ)) z = if k=j then (j.val:ℝ) else 0 := by
      by_cases h : k=j
      · subst k; exact (indicator_of_mem (show z∈A j from rfl) _).trans (by simp)
      · have nmem : z∉A k := fun eq => h (Fin.ext eq.symm)
        simp [indicator_of_not_mem nmem,h]
    rw [show (∑ k : Fin (H+1), (A k).indicator (fun _ => (k.val:ℝ)) z)=j.val by simp [ae]]
    cases e : (f z).2.isSome
    · rw [Set.indicator_of_mem (show z∈B from e)]; simp [charged,e,j]
    · rw [Set.indicator_of_not_mem (show z∉B from fun hz => Bool.noConfusion (e.symm.trans hz))]
      simp [charged,e,j]
  have ca (k : Fin (H+1)) : probability (extend H b) (.metadata (fun t _ => decide (t=k.val))) ε T 0 =
      (μ:Measure Ω).real (A k) := by simpa only [test,decide_eq_true_eq,A] using md (fun t _ => decide (t=k.val))
  have cb : probability (extend H b) (.metadata (fun _ direct => !direct)) ε T 0 =
      (μ:Measure Ω).real B := by simpa only [test,B,Bool.not_eq_true'] using md (fun _ direct => !direct)
  change charge T b ε U = ∫ z, charged U (f z) ∂(μ:Measure Ω)
  simp_rw [c]
  rw [integral_add (integrable_finset_sum _ fun k _ => (integrable_const _).indicator (am k)) ((integrable_const _).indicator bm),
    integral_finset_sum _ (fun k _ => (integrable_const _).indicator (am k)),integral_indicator_const U bm]
  simp only [charge,ca,cb,integral_indicator_const _ (am _),smul_eq_mul,mul_comm]

theorem public_tree_error_and_cost (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : ProbabilityMeasure Ω)
    {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) :
    ∃ T : Public (Cell n m) Y n m N H, ∀ b : Slots n m H → Option Y,
      (∀ p : Probe n m, |probability (extend H b) p ε T 0 -
        (μ:Measure Ω).real {z | test p ε (lastRecord P H z b).1 (lastRecord P H z b).2}| ≤ budget p γ) ∧
      (∀ U : ℝ, charge T b ε U = ∫ z, charged U (lastRecord P H z b) ∂(μ:Measure Ω)) := by
  classical
  obtain ⟨T,ht⟩ := public_feedback_table P H μ he hg hN
  refine ⟨T,fun b => ⟨ht b,fun U => ?_⟩⟩
  exact charge_of_metadata P H μ T b ε U (fun v => sub_eq_zero.mp (abs_nonpos_iff.mp (ht b (.metadata v))))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
