import MatrixGames.EquilibriumCertificates.CandidateValidation
import MatrixGames.EquilibriumCertificates.AmplifiedOracleRule
import MatrixGames.EquilibriumCertificates.SharpExpectedLower

/-! # A fixed-duration validation episode with uniformly positive acceptance -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
open MeasureTheory ProbabilityTheory Real Set Function Augmentation
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

private theorem duration (O H : ℕ) (K : ℕ → ℕ) (g : ℕ) :
    roundStart O H K g=O+∑ h∈Finset.range g,contestants H h*K h := by
  induction g with
  | zero => simp [roundStart]
  | succ g ih => rw [roundStart,ih,Finset.sum_range_succ,Nat.add_assoc]

theorem endTime_budget (X : Proposal n m) {ε c L : ℝ} (he : 0<ε) (hc : 0<c) (hL : 0<L) :
    (endTime X ε c L:ℝ) ≤ X.epoch+16*(n:ℝ)*m+67108864*((n:ℝ)+m)*c*L/ε^2 := by
  have pad (k : ℕ) [NeZero k] : 2^rounds k≤2*k := by
    by_cases small : 1<k
    · exact (padded_tree_size small).2
    · have eq : k=1 := by have := NeZero.pos k; omega
      simp [eq,rounds]
  have nr : (2:ℝ)^rounds n≤2*n := by exact_mod_cast pad n
  have mr : (2:ℝ)^rounds m≤2*m := by exact_mod_cast pad m
  have a := (query_budget he hc hL (rounds n) m).trans (mul_le_mul_of_nonneg_right nr (by positivity))
  have b := (query_budget he hc hL (rounds m) n).trans (mul_le_mul_of_nonneg_right mr (by positivity))
  have h : endTime X ε c L=X.epoch+queryBudget (rounds n) m ε c L+queryBudget (rounds m) n ε c L := by
    dsimp only [endTime,stop,rid,columnSetup,rowSetup]
    rw [duration,duration]; rfl
  rw [h]; push_cast
  have nn : (1:ℝ)≤n := by exact_mod_cast NeZero.pos n
  have mn : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
  calc
    _ ≤ _ := add_le_add (add_le_add_left a _) b
    _ ≤ _ := by
      have nr' : (n:ℝ)≤n*m := by simpa only [mul_one] using mul_le_mul_of_nonneg_left mn (Nat.cast_nonneg n)
      have mr' : (m:ℝ)≤n*m := by simpa only [one_mul] using mul_le_mul_of_nonneg_right nn (Nat.cast_nonneg m)
      ring_nf at nr' mr' ⊢
      linarith only [nr',mr']

def proposed (P : Rule n m) (H : ℕ) : Proposal n m where
  epoch := H
  report := validatedReport P (Selector.p (fun (_ : Fin n) (_ : Fin m) => 0), Selector.q (fun (_ : Fin n) (_ : Fin m) => 0)) H
  measurable_report := measurable_validatedReport .. 
  strategies := validatedReport_strategies _ _ ⟨(Selector.optimal _).1.1,(Selector.optimal _).2.1⟩ H

private theorem capped_bad {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (P : Rule n m) (E : CellLaws A c) (H : ℕ)
    {e : ℝ} (ok : globallyCorrect P c e (1/10)) (cheap : expected P E<ENNReal.ofReal ((H:ℝ)/10)) :
    (law E).real {ω | let y:=(proposed P H).report (atStage P ω H); ¬Good A e y.1 y.2} ≤ 1/5 := by
  classical
  have early : 9/10 ≤ (law E).real (earlyReturn P H) := by
    by_contra! low
    have le : law E (earlyReturn P H)≤ENNReal.ofReal (9/10) := by
      rw [←ENNReal.ofReal_toReal (measure_ne_top (law E) _)]
      exact ENNReal.ofReal_le_ofReal low.le
    have q := early_expected P E H (by norm_num : (0:ℝ)≤9/10) le
    rw [show (H:ℝ)*(1-9/10)=(H:ℝ)/10 by ring] at q
    exact (not_le_of_gt cheap) q
  have me : MeasurableSet (earlyReturn P H) := by
    have eq : earlyReturn P H=(fun ω => atStage P ω H) ⁻¹' seenStop P (H+1) := by
      ext ω; exact (cappedReturn_iff P ω H).symm
    rw [eq]; exact measurable_atStage P _ (seenStop_measurable _ _)
  have late := measureReal_add_measureReal_compl (μ:=law E) me
  rw [measureReal_univ_eq_one] at late
  have err := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ok A E).2
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/10),←measureReal_def] at err
  have sub : {ω | let y:=(proposed P H).report (atStage P ω H); ¬Good A e y.1 y.2} ⊆ (earlyReturn P H)ᶜ∪error P A e := by
    intro ω bad
    by_cases early : ω∈earlyReturn P H
    · right; obtain ⟨t,h,fs⟩ := early
      refine ⟨t,fs,fun good => bad ?_⟩
      change Good A e (validatedReport P _ H _).1 (validatedReport P _ H _).2
      rw [validatedReport_good_firstStop _ _ _ fs h good]; exact good
    · exact Or.inl early
  exact (measureReal_mono (μ:=law E) sub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Each fixed-duration episode returns a measurable proposal. The set of
accepted proposals has mass at least one half, and the mass of wrong
acceptances is at most half the requested error budget. -/
theorem episode_performance (P : Rule n m) (H : ℕ) {ε δ : ℝ} {c : ℝ≥0}
    (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10)
    (ok : globallyCorrect P c (ε/8) (1/10))
    (cheap : ∀ (A : Fin n → Fin m → ℝ) (E : CellLaws A c),expected P E<ENNReal.ofReal ((H:ℝ)/10)) :
    let X := proposed P H
    let L := 2*log (1/δ)
    let Q := validationRule X ε c L P
    ∀ (A : Fin n → Fin m → ℝ) (E : CellLaws A c),
      let h := fun ω => atStage Q ω (endTime X ε c L)
      1/2 ≤ (law E).real {ω | accept X ε c L (h ω)} ∧
      (law E).real {ω | let y:=episodeReport X (h ω); accept X ε c L (h ω) ∧ ¬Good A ε y.1 y.2} ≤ δ/2 := by
  classical
  let X := proposed P H
  let L := 2*log (1/δ)
  let Q := validationRule X ε c L P
  let r := endTime X ε c L
  have lg : 1≤log (1/δ) := by
    apply (le_log_iff_exp_le (by positivity : 0<1/δ)).mpr
    exact (le_of_lt exp_one_lt_d9).trans (by apply (le_div_iff₀ hd).mpr; linarith)
  have bd : 2*exp (-L)≤δ/2 := by
    have eq : -L=2*log δ := by simp [L,log_div]
    rw [eq,show 2*log δ=log δ+log δ by ring,exp_add,exp_log hd]
    nlinarith only [mul_le_mul_of_nonneg_left small hd.le,hd.le]
  dsimp only
  intro A E
  let h := fun ω => atStage Q ω r
  let ac := {ω | accept X ε c L (h ω)}
  let f := {ω | let y:=episodeReport X (h ω); ac ω ∧ ¬Good A ε y.1 y.2}
  let g := {ω | let y:=episodeReport X (h ω); ¬ac ω ∧ Good A (ε/8) y.1 y.2}
  have bad : (law E).real (f∪g)≤δ/2 := (validation_risk X P hc E he (show 1≤L by dsimp [L]; linarith)).trans bd
  have fs := (measureReal_mono (μ:=law E) (subset_union_left (t:=g) (s:=f))).trans bad
  refine ⟨?_,fs⟩
  have gc := (measureReal_mono (μ:=law E) (subset_union_right (t:=g) (s:=f))).trans bad
  let b := {ω | let y:=episodeReport X (h ω); ¬Good A (ε/8) y.1 y.2}
  have rec (ω) : episodeReport X (h ω)=X.report (atStage P ω H) := by
    unfold episodeReport
    have eo : X.epoch≤r := (roundStart_mono _ _ _ (show 0≤rounds n+1 from Nat.zero_le _)).trans (roundStart_mono _ _ _ (show 0≤rounds m+1 from Nat.zero_le _))
    change X.report (pastPrefix X.epoch (atStage Q ω r))=_
    rw [stage_prefix _ _ eo,original_history]; rfl
  have beq : b={ω | let y:=X.report (atStage P ω H); ¬Good A (ε/8) y.1 y.2} := by
    ext ω; change (¬Good _ _ _ _) ↔ _; rw [rec]; rfl
  have bc : (law E).real b ≤ 1/5 := by rw [beq]; exact capped_bad _ _ _ ok (cheap A E)
  have sb : acᶜ ⊆ b∪g := by
    intro ω no
    by_cases bg : Good A (ε/8) (episodeReport X (h ω)).1 (episodeReport X (h ω)).2
    · exact Or.inr ⟨no,bg⟩
    · exact Or.inl bg
  have low := (measureReal_mono (μ:=law E) sb).trans ((measureReal_union_le _ _).trans (add_le_add bc gc))
  have sum := measureReal_add_measureReal_compl (μ:=law E) (s:=ac)
    (measurable_atStage Q r (measurable_accept X ε c L))
  rw [measureReal_univ_eq_one] at sum
  change 1/2≤(law E).real ac
  linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
