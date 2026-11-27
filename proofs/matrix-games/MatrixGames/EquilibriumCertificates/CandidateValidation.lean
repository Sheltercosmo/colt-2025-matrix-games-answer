import MatrixGames.EquilibriumCertificates.TournamentRisk

/-! # Validating a history-selected candidate against both players' deviations -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
open MeasureTheory ProbabilityTheory Real Set Function Augmentation
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The decision's measurable report and the stage at which it is chosen. -/
structure Proposal (n m : ℕ) where
  epoch : ℕ
  report : Past → Answer n m
  measurable_report : Measurable report
  strategies : ∀ h, IsStrategy (report h).1 ∧ IsStrategy (report h).2

variable (X : Proposal n m) (ε c L : ℝ)

def rowSetup : Setup n m m n where
  origin := X.epoch
  depth := rounds n
  samples := allocationSize ε c L
  portfolio := fun h => (X.report h).2
  portfolio_m := measurable_snd.comp X.measurable_report
  portfolio_valid := fun h => (X.strategies h).2
  arm := fun i j => (i,j)
  leaf := fun j => ⟨j%n,Nat.mod_lt _ (NeZero.pos _)⟩
  sign := 1
  sign_bound := by norm_num

def columnSetup : Setup n m n m where
  origin := stop (rowSetup X ε c L)
  depth := rounds m
  samples := allocationSize ε c L
  portfolio := fun h => (X.report (pastPrefix X.epoch h)).1
  portfolio_m := (measurable_fst.comp X.measurable_report).comp (measurable_pastPrefix _)
  portfolio_valid := fun h => (X.strategies _).1
  arm := fun j i => (i,j)
  leaf := fun j => ⟨j%m,Nat.mod_lt _ (NeZero.pos _)⟩
  sign := -1
  sign_bound := by norm_num

abbrev rowEnd := stop (rowSetup X ε c L)
abbrev endTime := stop (columnSetup X ε c L)
def validationRule (base : Rule n m) := matchRule (columnSetup X ε c L) (matchRule (rowSetup X ε c L) base)
def accept (h : Past) := finalScore (rowSetup X ε c L) (pastPrefix (rowEnd X ε c L) h) +
    finalScore (columnSetup X ε c L) h ≤ ε/2
def episodeReport (h : Past) := X.report (pastPrefix X.epoch h)

omit [NeZero n] [NeZero m] in
theorem measurable_episodeReport : Measurable (episodeReport X) := X.measurable_report.comp (measurable_pastPrefix _)

omit [NeZero n] [NeZero m] in
private theorem measurable_finalScore {a k : ℕ} [NeZero a] [NeZero k] (T : Setup n m a k) : Measurable (finalScore T) := by
  let z := rootMatch T
  have eq : finalScore T=fun h => allScores T h z.1 z.2.val := funext (fun h => (score_index T z h).symm)
  rw [eq]; exact score_meas T _ _

theorem measurable_accept : MeasurableSet (accept X ε c L) :=
  measurableSet_le (((measurable_finalScore _).comp (measurable_pastPrefix _)).add (measurable_finalScore _)) measurable_const

omit [NeZero n] [NeZero m] in
private theorem start_le_end {a k : ℕ} (T : Setup n m a k) : T.origin≤stop T :=
  (roundStart_mono _ _ _) (show 0≤T.depth+1 from Nat.zero_le _)

theorem original_history (base : Rule n m) (ω : Tape n m) :
    atStage (validationRule X ε c L base) ω X.epoch=atStage base ω X.epoch := by
  let R := rowSetup X ε c L
  let C := columnSetup X ε c L
  have rc : X.epoch≤C.origin := start_le_end R
  exact (scheduleBatches_before (matchRule R base) (clock C) (fun z => width C z.1) (matchBatch C)
    (fun z => origin_le_start _ _ _ z) ω X.epoch rc).trans
    (scheduleBatches_before base (clock R) (fun z => width R z.1) (matchBatch R)
      (fun z => origin_le_start _ _ _ z) ω X.epoch le_rfl)

private theorem row_runs (base : Rule n m) (z : Match (rounds n)) (i : Fin (width (rowSetup X ε c L) z.1)) (h : Past) :
    (validationRule X ε c L base).cell (clock (rowSetup X ε c L) z+i.val) h =
    (matchBatch (rowSetup X ε c L) z).cell (pastPrefix (clock (rowSetup X ε c L) z) h) i := by
  let R := rowSetup X ε c L
  let C := columnSetup X ε c L
  let t := clock R z+i.val
  have lim : t<C.origin := (Nat.add_lt_add_left i.isLt _).trans_le (ends R z)
  have miss : ¬∃ u : Σ z' : Match C.depth,Fin (width C z'.1),t=clock C u.1+u.2.val := by
    rintro ⟨u,e⟩; have h1 : C.origin≤clock C u.1 := origin_le_start _ _ _ _; omega
  change (scheduleBatches (matchRule R base) (clock C) (fun z' => width C z'.1) (matchBatch C)).cell t h=_
  simp only [scheduleBatches,dif_neg miss]
  exact run_match R base z i h

omit [NeZero n] [NeZero m] in
private theorem leaf_surjective (N : ℕ) [NeZero N] (i : Fin N) :
    ∃ j : Fin (2^rounds N), (⟨j.val%N,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin N)=i :=
  ⟨⟨i.val,i.isLt.trans_le (Nat.le_pow_clog (by norm_num : 1<2) N)⟩,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

omit [NeZero n] [NeZero m] in
private theorem validation_geometry {A : Fin n → Fin m → ℝ} {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) {ε R C : ℝ} (he : 0<ε)
    (ru : ∀ i,rowPay A q i≤R+ε/16) (rl : ∃ i,R≤rowPay A q i+ε/16)
    (cu : ∀ j,-colPay A p j≤C+ε/16) (cl : ∃ j,C≤ -colPay A p j+ε/16) :
    (R+C≤ε/2 → Good A ε p q) ∧ (Good A (ε/8) p q → R+C≤ε/2) := by
  have u : baseline A p q≤R+ε/16 := calc
    _ ≤ ∑ i,p i*(R+ε/16) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ru i) (hp.1 i)
    _ = _ := by rw [←Finset.sum_mul,hp.2,one_mul]
  have l : -C-ε/16≤baseline A p q := by
    rw [baseline,expectedPay_comm]
    calc
      _ = ∑ j,(-C-ε/16)*q j := by rw [←Finset.mul_sum,hq.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by linarith [cu j]) (hq.1 j)
  constructor
  · intro acc
    exact ⟨hp,hq,fun i => by linarith [ru i],fun j => by linarith [cu j]⟩
  · rintro ⟨_,_,gr,gc⟩
    obtain ⟨i,hi⟩ := rl
    obtain ⟨j,hj⟩ := cl
    linarith [gr i,gc j]

/-- The rule either wrongfully accepts an invalid candidate or wrongfully
rejects an eighth-accuracy candidate with probability at most 2 exp(-L). -/
theorem validation_risk (base : Rule n m) {A : Fin n → Fin m → ℝ} {v : ℝ≥0} (hv : 0<v) (E : CellLaws A v)
    {ε L : ℝ} (he : 0<ε) (hL : 1≤L) :
    let Q := validationRule X ε v L base
    let hist := fun ω => atStage Q ω (endTime X ε v L)
    (law E).real {ω | let x:=episodeReport X (hist ω)
                      (accept X ε v L (hist ω) ∧ ¬Good A ε x.1 x.2) ∨
                      (¬accept X ε v L (hist ω) ∧ Good A (ε/8) x.1 x.2)} ≤ 2*exp (-L) := by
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
                  (¬accept X ε v L (hf ω) ∧ Good A (ε/8) y.1 y.2)} ⊆ F ∪ G := by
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
      (_ ∧ Good A (ε/8) (episodeReport X (hf ω)).1 (episodeReport X (hf ω)).2) at wrong
    rw [y,ac] at wrong
    rcases wrong with ⟨yes,no⟩|⟨no,yes⟩
    · exact no (g.1 yes)
    · exact no (g.2 yes)
  exact (measureReal_mono (μ:=law E) sub).trans ((measureReal_union_le _ _).trans ((add_le_add a b).trans_eq (two_mul _).symm))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
