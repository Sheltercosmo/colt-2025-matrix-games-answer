import MatrixGames.EquilibriumCertificates.PrivateSeedMixtures

/-! # Convex combinations inside the adaptive experiment -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ}

private def decideBranch {Y : Type*} (r : ℝ) (p q : Past → Y) (h : Past) : Y :=
  if h.1≤r then p (h.1/r,h.2) else q ((h.1-r)/(1-r),h.2)

private theorem branch_measurable {Y : Type*} [MeasurableSpace Y] (r : ℝ) {p q : Past → Y}
    (mp : Measurable p) (mq : Measurable q) : Measurable (decideBranch r p q) :=
  (mp.comp ((measurable_fst.div_const _).prodMk measurable_snd)).ite
    (measurableSet_le measurable_fst measurable_const)
    (mq.comp (((measurable_fst.sub_const _).div_const _).prodMk measurable_snd))

def mixRule (r : ℝ) (P Q : Rule n m) : Rule n m where
  cell t := decideBranch r (P.cell t) (Q.cell t)
  halt t := decideBranch r (P.halt t) (Q.halt t)
  advice t := decideBranch r (P.advice t) (Q.advice t)
  cell_m t := branch_measurable r (P.cell_m t) (Q.cell_m t)
  halt_m t := branch_measurable r (P.halt_m t) (Q.halt_m t)
  advice_m t := branch_measurable r (P.advice_m t) (Q.advice_m t)

private def agrees (M P : Rule n m) (f : ℝ → ℝ) (ω : Tape n m) :=
  (∀ t, stops M t (seedTape f ω) ↔ stops P t ω) ∧
  ∀ t, M.advice t (atStage M (seedTape f ω) t) = P.advice t (atStage P ω t)

private theorem agrees_of_seed (M P : Rule n m) (f : ℝ → ℝ) (ω : Tape n m)
    (c : ∀ t h, M.cell t (f (ω none),h) = P.cell t (ω none,h))
    (s : ∀ t h, M.halt t (f (ω none),h) = P.halt t (ω none,h))
    (a : ∀ t h, M.advice t (f (ω none),h) = P.advice t (ω none,h)) :
    agrees M P f ω := by
  have hist (t : ℕ) : history M (seedTape f ω) t = history P ω t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [history,ih,seedTape,c]
  constructor
  · intro t
    unfold stops atStage
    rw [hist]
    exact iff_of_eq (congrArg (· = true) (s _ _))
  · intro t
    unfold atStage
    rw [hist]
    exact a _ _

private theorem branch_agreement (P Q : Rule n m) {r : ℝ} (hr : 0<r) (hr' : r<1)
    (ω : Tape n m) (u : ω none ∈ Ioc 0 1) :
    agrees (mixRule r P Q) P (affineSeed 0 r) ω ∧ agrees (mixRule r P Q) Q (affineSeed r (1-r)) ω := by
  have l : r*ω none ≤ r := by simpa using mul_le_mul_of_nonneg_left u.2 hr.le
  have h : ¬ r+(1-r)*ω none ≤ r := by linarith [mul_pos (sub_pos.mpr hr') u.1]
  have leftEq : r*ω none/r=ω none := by field_simp
  have rightEq : (r+(1-r)*ω none-r)/(1-r)=ω none := by field_simp [ne_of_gt (sub_pos.mpr hr')]
  constructor
  · apply agrees_of_seed <;> intro t hist <;> simp [mixRule,decideBranch,affineSeed,l,leftEq]
  · apply agrees_of_seed <;> intro t hist <;> simp [mixRule,decideBranch,affineSeed,h,rightEq,ne_of_gt (sub_pos.mpr hr')]

private theorem agrees_error {M P : Rule n m} {f : ℝ → ℝ} {ω : Tape n m} (h : agrees M P f ω)
    (A : Fin n → Fin m → ℝ) (ε : ℝ) : seedTape f ω∈error M A ε ↔ ω∈error P A ε := by
  simp only [error,mem_setOf_eq,firstStop,h.1,h.2]

private theorem agrees_count {M P : Rule n m} {f : ℝ → ℝ} {ω : Tape n m} (h : agrees M P f ω) :
    count M (seedTape f ω) = count P ω := by
  classical
  unfold count
  apply tsum_congr
  intro t
  have ok : (∀ j : Fin (t+1), ¬stops M j (seedTape f ω)) ↔ ∀ j : Fin (t+1), ¬stops P j ω :=
    forall_congr' fun j => not_congr (h.1 j)
  by_cases s : ∀ j : Fin (t+1), ¬stops M j (seedTape f ω)
  · rw [if_pos s,if_pos (ok.mp s)]
  · rw [if_neg s,if_neg (fun h => s (ok.mpr h))]

private theorem unit_seed {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    ∀ᵐ ω ∂law E, ω none∈Ioc (0:ℝ) 1 := by
  apply (ae_map_iff (measurable_pi_apply _).aemeasurable measurableSet_Ioc).mp
  rw [marginal_map]
  exact ae_restrict_mem measurableSet_Ioc

private theorem affine_meas (b a : ℝ) : Measurable (affineSeed b a) := by unfold affineSeed; fun_prop

theorem mixed_expected (P Q : Rule n m) {r : ℝ} (hr : 0<r) (hr' : r<1)
    {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    expected (mixRule r P Q) E = ENNReal.ofReal r * expected P E +
      ENNReal.ofReal (1-r)*expected Q E := by
  let M := mixRule r P Q
  change (∫⁻ ω, count M ω ∂law E) = _
  rw [←split_tape_law E hr hr',lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_map (measurable_count M) (measurable_seedTape (affine_meas _ _)),
    lintegral_map (measurable_count M) (measurable_seedTape (affine_meas _ _))]
  refine congrArg₂ (·+·) (congrArg (_*·) (lintegral_congr_ae ?_)) (congrArg (_*·) (lintegral_congr_ae ?_))
  · filter_upwards [unit_seed E] with ω h using agrees_count (branch_agreement P Q hr hr' ω h).1
  · filter_upwards [unit_seed E] with ω h using agrees_count (branch_agreement P Q hr hr' ω h).2

private theorem measure_mixed_event {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c)
    {r : ℝ} (hr : 0<r) (hr' : r<1) (S U V : Set (Tape n m)) (mS : MeasurableSet S)
    (left : ∀ᵐ ω ∂law E, seedTape (affineSeed 0 r) ω∈S ↔ ω∈U)
    (right : ∀ᵐ ω ∂law E, seedTape (affineSeed r (1-r)) ω∈S ↔ ω∈V) :
    law E S = ENNReal.ofReal r*law E U + ENNReal.ofReal (1-r)*law E V := by
  calc
    _ = (ENNReal.ofReal r • (law E).map (seedTape (affineSeed 0 r)) +
        ENNReal.ofReal (1-r) • (law E).map (seedTape (affineSeed r (1-r)))) S := by rw [split_tape_law E hr hr']
    _ = _ := by
      simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,
        Measure.map_apply (measurable_seedTape (affine_meas _ _)) mS]
      have hl : seedTape (affineSeed 0 r) ⁻¹' S =ᵐ[law E] U := left.mono fun _ h => propext h
      have hr2 : seedTape (affineSeed r (1-r)) ⁻¹' S =ᵐ[law E] V := right.mono fun _ h => propext h
      rw [measure_congr hl,measure_congr hr2]

theorem mixed_correct_at {P Q : Rule n m} {c : ℝ≥0} {ε α β r : ℝ}
    {A : Fin n→Fin m→ℝ} (E : CellLaws A c)
    (validP : (∀ᵐ ω ∂law E, ∃ t, stops P t ω) ∧ law E (error P A ε) ≤ ENNReal.ofReal α)
    (validQ : (∀ᵐ ω ∂law E, ∃ t, stops Q t ω) ∧ law E (error Q A ε) ≤ ENNReal.ofReal β)
    (ha : 0≤α) (hb : 0≤β) (hr : 0<r) (hr' : r<1) :
    (∀ᵐ ω ∂law E, ∃ t, stops (mixRule r P Q) t ω) ∧
    law E (error (mixRule r P Q) A ε) ≤ ENNReal.ofReal (r*α+(1-r)*β) := by
  let M := mixRule r P Q
  constructor
  · have mS : MeasurableSet {ω | ¬∃ t, stops M t ω} :=
      (show MeasurableSet {ω | ∃ t, stops M t ω} by
        rw [setOf_exists]; exact .iUnion (stops_measurable M)).compl
    apply ae_iff.mpr
    have mixed := measure_mixed_event E hr hr' _ {ω | ¬∃ t, stops P t ω} {ω | ¬∃ t, stops Q t ω} mS
      (by filter_upwards [unit_seed E] with ω h
          simp only [mem_setOf_eq,(branch_agreement P Q hr hr' ω h).1.1,M])
      (by filter_upwards [unit_seed E] with ω h
          simp only [mem_setOf_eq,(branch_agreement P Q hr hr' ω h).2.1,M])
    simpa only [ae_iff.mp validP.1,ae_iff.mp validQ.1,mul_zero,add_zero] using mixed
  · have eq := measure_mixed_event E hr hr' _ _ _ (measurable_error M A ε)
      (by filter_upwards [unit_seed E] with ω h using agrees_error (branch_agreement P Q hr hr' ω h).1 A ε)
      (by filter_upwards [unit_seed E] with ω h using agrees_error (branch_agreement P Q hr hr' ω h).2 A ε)
    rw [eq,ENNReal.ofReal_add (mul_nonneg hr.le ha) (mul_nonneg (sub_nonneg.mpr hr'.le) hb),
      ENNReal.ofReal_mul hr.le,ENNReal.ofReal_mul (sub_nonneg.mpr hr'.le)]
    exact add_le_add (mul_le_mul_left' validP.2 _) (mul_le_mul_left' validQ.2 _)

theorem mixed_global {P Q : Rule n m} {c : ℝ≥0} {ε α β r : ℝ}
    (validP : globallyCorrect P c ε α) (validQ : globallyCorrect Q c ε β)
    (ha : 0≤α) (hb : 0≤β) (hr : 0<r) (hr' : r<1) :
    globallyCorrect (mixRule r P Q) c ε (r*α+(1-r)*β) := by
  intro A E
  exact mixed_correct_at E (validP A E) (validQ A E) ha hb hr hr'

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
