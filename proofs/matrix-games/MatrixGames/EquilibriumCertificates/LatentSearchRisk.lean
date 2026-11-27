import MatrixGames.EquilibriumCertificates.StoppedPayoffWindows
import MatrixGames.EquilibriumCertificates.RareSuccessPacking

/-! # A row search requires successful estimation of two latent payoffs -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch
open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
local instance decision (p : Prop) : Decidable p := Classical.propDecidable p
variable {n m : ℕ} [NeZero n] [NeZero m]
abbrev Ordinary (n : ℕ) [NeZero n] := {i : Fin n // i≠0}

private def eligible (u : Fin n→ℝ) (i : Ordinary n) := IsStrategy u ∧ 1/3≤u i.val

omit [NeZero m] in
private theorem eligible_m (i : Ordinary n) : MeasurableSet {x : Answer n m | eligible x.1 i} := by
  simp only [eligible,IsStrategy,Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · apply MeasurableSet.iInter; intro j
      exact measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_fst)
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_fst) measurable_const
  · exact measurableSet_le measurable_const ((measurable_pi_apply _).comp measurable_fst)

private theorem at_most_three (u : Fin n→ℝ) : (Finset.univ.filter (eligible u)).card≤3 := by
  classical
  by_cases ok : IsStrategy u
  · let S := Finset.univ.filter (eligible u)
    have each i (hi : i∈S) : 1/3≤u i.val := (Finset.mem_filter.mp hi).2.2
    have lower := Finset.sum_le_sum (s:=S) (fun i hi => each i hi)
    have dom : ∑ i∈S,u i.val≤∑ i,u i := by
      have eq : (∑ i∈S,u i.val) = ∑ j∈S.image Subtype.val,u j :=
        (Finset.sum_image (fun _ _ _ _ e => Subtype.val_injective e)).symm
      rw [eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ok.1 i)
    rw [ok.2] at dom
    simp only [Finset.sum_const,nsmul_eq_mul] at lower
    exact_mod_cast (show (S.card:ℝ)≤3 by linarith)
  · have eq : Finset.univ.filter (eligible u)=∅ := Finset.eq_empty_iff_forall_not_mem.mpr
      (fun i hi => ok (Finset.mem_filter.mp hi).2.1)
    rw [eq,Finset.card_empty]; omega

omit [NeZero m] in
private theorem score_sum (P : Rule n m) (μ : Measure (Tape n m)) [IsProbabilityMeasure μ]
    (F : Answer n m→Prop) (mf : MeasurableSet {x|F x}) :
    (∑ i : Ordinary n, μ.real (stoppedWith P fun x => eligible x.1 i ∧ F x)) ≤
      3*μ.real (stoppedWith P F) := by
  classical
  let S i := stoppedWith P (fun x => eligible x.1 i ∧ F x)
  let W := stoppedWith P F
  have ms i : MeasurableSet (S i) := measurable_stoppedWith P ((eligible_m i).inter mf)
  have mW : MeasurableSet W := measurable_stoppedWith P mf
  have bound (ω : Tape n m) : (∑ i,(S i).indicator (fun _ => (1:ℝ≥0∞)) ω) ≤ W.indicator (fun _ => 3) ω := by
    by_cases returned : ω∈W
    · obtain ⟨t,fs,ok⟩ := returned
      let x := P.advice t (atStage P ω t)
      have same i : ω∈S i ↔ eligible x.1 i := by
        constructor
        · rintro ⟨s,st,hit,_⟩
          rcases lt_trichotomy s t with h|h|h
          · exact False.elim (fs.2 ⟨s,h⟩ st.1)
          · subst s; exact hit
          · exact False.elim (st.2 ⟨t,h⟩ fs.1)
        · intro hit; exact ⟨t,fs,hit,ok⟩
      rw [Set.indicator_of_mem (show ω∈W from ⟨t,fs,ok⟩)]
      simp only [Set.indicator,same,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast at_most_three x.1
    · have no i : ω∉S i := fun ⟨t,st,_,ok⟩ => returned ⟨t,st,ok⟩
      simp [Set.indicator_of_not_mem,no,returned]
  have h := lintegral_mono (μ:=μ) bound
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (ms i)),lintegral_indicator mW,lintegral_const,
    Measure.restrict_apply_univ] at h
  simp only [lintegral_indicator,ms,lintegral_const,Measure.restrict_apply_univ,one_mul] at h
  have q := ENNReal.toReal_mono (show 3*μ W≠∞ by finiteness) h
  simpa only [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),ENNReal.toReal_mul,ENNReal.toReal_ofNat,
    ←measureReal_def] using q

omit [NeZero n] [NeZero m] in
private theorem valid_prob {P : Rule n m} {c : ℝ≥0} {ε δ : ℝ} (correct : globallyCorrect P c ε δ)
    (hd : 0≤δ) (B : Fin n→Fin m→ℝ) (E : CellLaws B c) :
    1-δ≤(law E).real (stoppedWith P fun x => Good B ε x.1 x.2) := by
  let U := stoppedWith P (fun x => Good B ε x.1 x.2)
  have all : ∀ᵐ ω ∂law E, ω∈U∪error P B ε := by
    classical
    filter_upwards [(correct B E).1] with ω h
    let t := Nat.find h
    have fs : firstStop P t ω := ⟨Nat.find_spec h,fun i => Nat.find_min h i.isLt⟩
    by_cases ok : Good B ε (P.advice t (atStage P ω t)).1 (P.advice t (atStage P ω t)).2
    · exact Or.inl ⟨t,fs,ok⟩
    · exact Or.inr ⟨t,fs,ok⟩
  have full : (U∪error P B ε:Set (Tape n m)) =ᵐ[law E] Set.univ := ae_eq_univ.mpr all
  have h := measureReal_union_le (μ:=law E) U (error P B ε)
  rw [measureReal_congr full,measureReal_univ_eq_one] at h
  have risk := ENNReal.toReal_mono ENNReal.ofReal_ne_top (correct B E).2
  rw [ENNReal.toReal_ofReal hd] at risk; change (law E).real (error P B ε)≤δ at risk
  change 1-δ≤(law E).real U; linarith

variable [Nontrivial (Fin m)]

theorem hidden_search_tradeoff (P : Rule n m) {ε δ T : ℝ} (he : 0<ε) (hd : 0≤δ)
    (ok : globallyCorrect P 1 ε δ) (tp : 0≤T) (price : ∀ A, expected P (gaussianCells A)≤ENNReal.ofReal T)
    (G U : ℝ) (z : Fin 3→ℝ) (bd : ∀ j, |z j|≤U) (large : 100*(U+100*ε+ε)≤G) :
    let A := shiftedBoard (reference G) channel z
    ((Fintype.card (Ordinary n):ℕ):ℝ)*(1-δ) ≤ 6*(law (gaussianCells A)).real
      (stoppedWith P (reportWindow G (100*ε) (12*ε) z)) + (100*ε)^2*T := by
  classical
  let A : Fin n→Fin m→ℝ := shiftedBoard (reference G) channel z
  let μ := law (gaussianCells A)
  let h := 100*ε
  let F := reportWindow (n:=n) (m:=m) G h (12*ε) z
  let S (i : Ordinary n) := {x : Answer n m | eligible x.1 i ∧ F x}
  have mf : MeasurableSet {x|F x} := reportWindow_m G h _ _ _ measurable_const measurable_id
  have ms i : MeasurableSet (S i) := (eligible_m i).inter mf
  let B i := planted G h z (i : Ordinary n).val (m:=m)
  have each (i : Ordinary n) : 1-δ≤(law (gaussianCells (B i))).real (stoppedWith P fun x => x∈S i) := by
    apply (valid_prob ok hd (B i) _).trans (measureReal_mono ?_)
    rintro ω ⟨t,fs,good⟩; have y := recover G U ε z i.val i.property he bd large good
    exact ⟨t,fs,⟨good.1,y.1⟩,y.2⟩
  have charged := RareEvents.shifted_event_family P A (fun i : Ordinary n => bump i.val h) (sq_nonneg h)
    (reference_budget h) S ms (fun B => (ok B (gaussianCells B)).1) tp (price A)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  apply sum.trans (charged.trans ?_)
  have select := score_sum P μ F mf
  change 2*(∑ i : Ordinary n,μ.real (stoppedWith P fun x => eligible x.1 i ∧ F x))+h^2*T ≤ 6*μ.real (stoppedWith P F)+h^2*T
  nlinarith only [select]
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch

