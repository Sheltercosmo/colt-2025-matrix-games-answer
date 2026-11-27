import MatrixGames.EquilibriumCertificates.ValidationEpisode

/-! # Validating a proposed pair with small duality gap -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
open MeasureTheory ProbabilityTheory Real Set Function Augmentation
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The upper best-response payoff minus the lower best-response payoff. -/
def dualityGap (A : Fin n→Fin m→ℝ) (p : Fin n→ℝ) (q : Fin m→ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (rowPay A q) - Finset.univ.inf' Finset.univ_nonempty (colPay A p)

theorem deviation_le_gap (A : Fin n→Fin m→ℝ) (p : Fin n→ℝ) (q : Fin m→ℝ) (i : Fin n) (j : Fin m) :
    rowPay A q i - colPay A p j ≤ dualityGap A p q :=
  sub_le_sub (Finset.le_sup' _ (Finset.mem_univ i)) (Finset.inf'_le _ (Finset.mem_univ j))

open private row_runs leaf_surjective validation_geometry start_le_end from MatrixGames.EquilibriumCertificates.CandidateValidation

variable (X : Proposal n m)

/-- With one fresh tournament for each player, the union of false acceptance
and false rejection on the quarter-gap region has probability at most twice
the exponential tournament error. The proposal can be chosen using earlier data. -/
theorem validation_gap_risk (base : Rule n m) {A : Fin n → Fin m → ℝ} {v : ℝ≥0} (hv : 0<v) (E : CellLaws A v)
    {ε L : ℝ} (he : 0<ε) (hL : 1≤L) :
    let Q := validationRule X ε v L base
    let hist := fun ω => atStage Q ω (endTime X ε v L)
    (law E).real {ω | let x:=episodeReport X (hist ω)
                      (accept X ε v L (hist ω) ∧ ¬Good A ε x.1 x.2) ∨
                      (¬accept X ε v L (hist ω) ∧ dualityGap A x.1 x.2 ≤ ε/4)} ≤ 2*exp (-L) := by
  classical
  let R := rowSetup X ε v L
  let C := columnSetup X ε v L
  let Q := validationRule X ε v L base
  let h0 ω := atStage Q ω X.epoch
  let hr ω := atStage Q ω (stop R)
  let hf ω := atStage Q ω (stop C)
  let x ω := X.report (h0 ω)
  let r ω := finalScore R (hr ω)
  let s ω := finalScore C (hf ω)
  let F := {ω | (∃ i,r ω+ε/16 < rowPay A (x ω).2 i) ∨ ∀ i,rowPay A (x ω).2 i+ε/16<r ω}
  let G := {ω | (∃ j,s ω+ε/16 < -colPay A (x ω).1 j) ∨ ∀ j,-colPay A (x ω).1 j+ε/16<s ω}
  have er : X.epoch≤stop R := start_le_end R
  have rc : stop R≤stop C := start_le_end C
  have p0 ω : pastPrefix X.epoch (hf ω)=h0 ω := stage_prefix _ _ (er.trans rc)
  have pr ω : pastPrefix X.epoch (hr ω)=h0 ω := stage_prefix _ _ er
  have pc ω : pastPrefix (stop R) (hf ω)=hr ω := stage_prefix _ _ rc
  have rowpay ω i : payoff R A (h0 ω) i = rowPay A (x ω).2 i := by
    simp [payoff,R,rowSetup,x,rowPay,mul_comm]
  have colpay ω j : payoff C A (hr ω) j = -colPay A (x ω).1 j := by
    simp [payoff,C,columnSetup,x,colPay,pr]
  have a := maximum_estimation R hv E Q (row_runs X ε v L base) he hL (fun _ => rfl) (leaf_surjective n)
  have b := maximum_estimation C hv E Q (run_match C (matchRule R base)) he hL (fun _ => rfl) (leaf_surjective m)
  change (law E).real {ω | (∃ i,r ω+ε/16<payoff R A (h0 ω) i) ∨ ∀ i,payoff R A (h0 ω) i+ε/16<r ω} ≤ _ at a
  change (law E).real {ω | (∃ j,s ω+ε/16<payoff C A (hr ω) j) ∨ ∀ j,payoff C A (hr ω) j+ε/16<s ω} ≤ _ at b
  simp_rw [rowpay] at a
  simp_rw [colpay] at b
  have sub : {ω | let y:=episodeReport X (hf ω)
                  (accept X ε v L (hf ω) ∧ ¬Good A ε y.1 y.2) ∨
                  (¬accept X ε v L (hf ω) ∧ dualityGap A y.1 y.2 ≤ ε/4)} ⊆ F ∪ G := by
    intro ω wrong; by_contra hn
    have nf : ¬((∃ i,r ω+ε/16 < rowPay A (x ω).2 i) ∨ ∀ i,rowPay A (x ω).2 i+ε/16<r ω) := fun h => hn (Or.inl h)
    have ng : ¬((∃ j,s ω+ε/16 < -colPay A (x ω).1 j) ∨ ∀ j,-colPay A (x ω).1 j+ε/16<s ω) := fun h => hn (Or.inr h)
    push_neg at nf ng
    have g := validation_geometry (X.strategies (h0 ω)).1 (X.strategies (h0 ω)).2 he nf.1 nf.2 ng.1 ng.2
    have ac : accept X ε v L (hf ω) ↔ r ω+s ω≤ε/2 := by
      change finalScore R (pastPrefix (stop R) (hf ω))+s ω≤ε/2 ↔ _
      rw [pc]
    have y : episodeReport X (hf ω)=x ω := by unfold episodeReport; rw [p0]
    change (_ ∧ ¬Good A ε (episodeReport X (hf ω)).1 (episodeReport X (hf ω)).2) ∨
      (_ ∧ dualityGap A (episodeReport X (hf ω)).1 (episodeReport X (hf ω)).2 ≤ ε/4) at wrong
    rw [y,ac] at wrong
    rcases wrong with ⟨yes,no⟩|⟨no,yes⟩
    · exact no (g.1 yes)
    · obtain ⟨i,ri⟩ := nf.2
      obtain ⟨j,cj⟩ := ng.2
      exact no (by linarith [deviation_le_gap A (x ω).1 (x ω).2 i j])
  exact (measureReal_mono (μ:=law E) sub).trans ((measureReal_union_le _ _).trans ((add_le_add a b).trans_eq (two_mul _).symm))


/-- The validation procedure at error probability α. Its horizon includes the
proposal's initial observation history, followed by a deterministic number of
fresh samples. A false acceptance or a rejection within the quarter-gap region
has total probability at most α. -/
theorem validation_by_duality_gap (base : Rule n m) {A : Fin n→Fin m→ℝ} {v : ℝ≥0} (hv : 0<v)
    (E : CellLaws A v) {ε α : ℝ} (he : 0<ε) (ha : 0<α) (small : α≤1/10) :
    let L := 2*log (1/α)
    let H := endTime X ε v L
    let Q := validationRule X ε v L base
    let h := fun ω => atStage Q ω H
    (H:ℝ) ≤ X.epoch+16*(n:ℝ)*m+134217728*((n:ℝ)+m)*(v:ℝ)*log (1/α)/ε^2 ∧
      (law E).real {ω |
        let x := episodeReport X (h ω)
        (accept X ε v L (h ω) ∧ ¬Good A ε x.1 x.2) ∨
        (¬accept X ε v L (h ω) ∧ dualityGap A x.1 x.2 ≤ ε/4)} ≤ α := by
  let L := 2*log (1/α)
  have lg : 1≤log (1/α) := by
    apply (le_log_iff_exp_le (by positivity : 0<1/α)).mpr
    exact (le_of_lt exp_one_lt_d9).trans (by apply (le_div_iff₀ ha).mpr; linarith)
  have hL : 1≤L := by dsimp [L]; linarith
  dsimp only
  refine ⟨?_,(validation_gap_risk X base hv E he hL).trans ?_⟩
  · exact (endTime_budget X he (by exact_mod_cast hv) (zero_lt_one.trans_le hL)).trans_eq (by dsimp [L];ring)
  · have eq : -L=2*log α := by simp [L,log_div]
    rw [eq,show 2*log α=log α+log α by ring,exp_add,exp_log ha]
    nlinarith only [mul_le_mul_of_nonneg_left small ha.le,ha.le]

omit [NeZero n] [NeZero m] in
def fixedProposal (p : Fin n→ℝ) (q : Fin m→ℝ) (hp : IsStrategy p) (hq : IsStrategy q) :
    Proposal n m := ⟨0,fun _ => (p,q),measurable_const,fun _ => ⟨hp,hq⟩⟩

/-- For a fixed candidate the same test accepts with probability at least
one minus α throughout the closed ε/4 duality-gap region. It accepts each
invalid candidate with probability at most α. -/
theorem fixed_candidate_validation (base : Rule n m) {A : Fin n→Fin m→ℝ} {v : ℝ≥0} (hv : 0<v)
    (E : CellLaws A v) (p : Fin n→ℝ) (q : Fin m→ℝ) (hp : IsStrategy p) (hq : IsStrategy q)
    {ε α : ℝ} (he : 0<ε) (ha : 0<α) (small : α≤1/10) :
    let X := fixedProposal p q hp hq
    let L := 2*log (1/α)
    let H := endTime X ε v L
    let Q := validationRule X ε v L base
    let accepted := {ω | accept X ε v L (atStage Q ω H)}
    (H:ℝ) ≤ 16*(n:ℝ)*m+134217728*((n:ℝ)+m)*(v:ℝ)*log (1/α)/ε^2 ∧
      (dualityGap A p q≤ε/4 → 1-α≤(law E).real accepted) ∧
      (¬ Good A ε p q → (law E).real accepted≤α) := by
  let X := fixedProposal p q hp hq
  let L := 2*log (1/α)
  let H := endTime X ε v L
  let Q := validationRule X ε v L base
  let acc := {ω | accept X ε v L (atStage Q ω H)}
  obtain ⟨cost,risk⟩ := validation_by_duality_gap X base hv E he ha small
  change (law E).real {ω | (ω∈acc ∧ ¬Good A ε p q) ∨ (ω∉acc ∧ dualityGap A p q≤ε/4)}≤α at risk
  refine ⟨by simpa [X,fixedProposal] using cost,?_,?_⟩
  · intro gap
    have r := (measureReal_mono (μ:=law E) (s₁:=accᶜ) (fun _ h => Or.inr ⟨h,gap⟩)).trans risk
    have m : MeasurableSet acc := measurable_atStage Q H (measurable_accept X ε v L)
    have sum := measureReal_add_measureReal_compl (μ:=law E) m
    rw [measureReal_univ_eq_one] at sum
    change 1-α≤(law E).real acc
    linarith
  · intro bad
    exact (measureReal_mono (μ:=law E) (s₁:=acc) (fun _ h => Or.inl ⟨h,bad⟩)).trans risk

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout

