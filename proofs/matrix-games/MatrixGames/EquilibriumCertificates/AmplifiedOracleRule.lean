import MatrixGames.EquilibriumCertificates.AmplifiedOracleLaw
import MatrixGames.EquilibriumCertificates.CappedReports
import MatrixGames.EquilibriumCertificates.ScreenedSampling
import MatrixGames.EquilibriumCertificates.GatedSampling

/-! # Running an adaptive oracle on replicated observations -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.AmplifiedOracle
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

/-- The private seed and the completed simulated observations. -/
def compress (t : ℕ) (h : Past) : Past :=
  (h.1,fun j => if j<t then summary (fun i : Fin 64 => h.2 (64*j+i)) else 0)

private theorem measurable_compress (t : ℕ) : Measurable (compress t) := by
  apply Measurable.prodMk measurable_fst
  apply measurable_pi_lambda; intro j
  by_cases hj : j<t
  · simp only [hj,if_true]; exact measurable_summary.comp (measurable_pi_lambda _ fun _ => measurable_snd.eval)
  · simp only [if_neg hj]; exact measurable_const

def simulate (P : Rule n m) : Rule n m where
  cell r h := P.cell (r/64) (compress (r/64) h)
  halt r h := if r%64=0 then P.halt (r/64) (compress (r/64) h) else false
  advice r h := P.advice (r/64) (compress (r/64) h)
  cell_m r := (P.cell_m _).comp (measurable_compress _)
  halt_m r := by split <;> first | exact (P.halt_m _).comp (measurable_compress _) | exact measurable_const
  advice_m r := (P.advice_m _).comp (measurable_compress _)

private theorem stable (Q : Rule n m) (ω : Tape n m) {r s : ℕ} (h : 64*s≤r) :
    compress s (atStage Q ω r)=compress s (atStage Q ω (64*s)) := by
  refine Prod.ext (by rfl) ?_; funext j
  by_cases hj : j<s
  · simp only [compress,if_pos hj]
    apply congrArg summary; funext u
    have st : 64*j+u<64*s := by have := u.isLt; omega
    exact (history_recorded Q ω (st.trans_le h)).trans (history_recorded Q ω st).symm
  · simp [compress,hj]

theorem simulate_stage (P : Rule n m) (ω : Tape n m) (s : ℕ) :
    compress s (atStage (simulate P) ω (64*s)) = atStage P (replicate ω) s := by
  let Q := simulate P
  induction s with
  | zero =>
    refine Prod.ext (by rfl) ?_; funext j; simp [compress,atStage,history]
  | succ s ih =>
    have stage (u : Fin 64) : Q.cell (64*s+u) (atStage Q ω (64*s+u)) =
        P.cell s (atStage P (replicate ω) s) := by
      change P.cell ((64*s+u)/64) (compress ((64*s+u)/64) _) = _
      rw [show (64*s+u.val)/64=s by have := u.isLt; omega,stable Q ω (by omega),ih]
    refine Prod.ext (by rfl) ?_; funext j
    change (if j<s+1 then summary (fun i : Fin 64 => (atStage Q ω (64*(s+1))).2 (64*j+i)) else 0) =
      history P (replicate ω) (s+1) j
    by_cases js : j=s
    · subst j
      rw [if_pos (by omega),history,Function.update_self]
      change summary _ = summary _
      apply congrArg summary; funext i
      have hi : 64*s+i.val<64*(s+1) := by have := i.isLt; omega
      change history Q ω (64*(s+1)) (64*s+i.val) = _
      rw [history_recorded Q ω hi,stage]
      rfl
    · rw [history,Function.update_of_ne js]
      have pj := congrFun (congrArg Prod.snd ih) j
      change (compress s (atStage Q ω (64*s))).2 j = history P (replicate ω) s j at pj
      by_cases lt : j<s
      · rw [if_pos (by omega)]
        rw [←pj]
        change summary _ = if j<s then _ else _
        rw [if_pos lt]
        apply congrArg summary; funext u
        have st : 64*j+u.val<64*s := by have := u.isLt; omega
        exact (history_recorded Q ω (st.trans_le (by omega : 64*s≤64*(s+1)))).trans (history_recorded Q ω st).symm
      · rw [if_neg (by omega)]
        exact (show 0=history P (replicate ω) s j from by simpa only [compress,if_neg lt] using pj)

theorem simulate_stops (P : Rule n m) (ω : Tape n m) (t : ℕ) :
    stops (simulate P) t ω ↔ t=64*(t/64) ∧ stops P (t/64) (replicate ω) := by
  by_cases h : t%64=0
  · have eq : t=64*(t/64) := by omega
    have hs : compress (t/64) (atStage (simulate P) ω t) = atStage P (replicate ω) (t/64) := by
      exact (congrArg (fun r => compress (t/64) (atStage (simulate P) ω r)) eq).trans (simulate_stage P ω (t/64))
    change (if t%64=0 then _ else false)=true ↔ _
    rw [if_pos h,hs]; exact ⟨fun e => ⟨eq,e⟩,fun e => e.2⟩
  · change (if t%64=0 then _ else false)=true ↔ _
    rw [if_neg h]; simp [show t≠64*(t/64) by omega]

theorem simulate_first (P : Rule n m) (ω : Tape n m) (s : ℕ) :
    firstStop (simulate P) (64*s) ω ↔ firstStop P s (replicate ω) := by
  have atBlock (j : ℕ) : stops (simulate P) (64*j) ω ↔ stops P j (replicate ω) := by
    simp only [simulate_stops,Nat.mul_div_cancel_left _ (by norm_num : 0<64),true_and]
  constructor
  · rintro ⟨f,no⟩
    refine ⟨(atBlock _).mp f,fun j h => no ⟨64*j,by have := j.isLt; omega⟩ ((atBlock _).mpr h)⟩
  · rintro ⟨f,no⟩
    refine ⟨(atBlock _).mpr f,fun j h => ?_⟩
    obtain ⟨eq,st⟩ := (simulate_stops P ω j).mp h
    exact no ⟨j.val/64,by have := j.isLt; omega⟩ st

private theorem term_m (P : Rule n m) : MeasurableSet {ω | ∃ t,stops P t ω} := by
  rw [setOf_exists]; exact MeasurableSet.iUnion (stops_measurable P)

private theorem pulled_termination {ε δ : ℝ} {E : CellLaws A c} {P : Rule n m}
    (correct : globallyCorrect P c (8*ε) δ) : ∀ᵐ ω ∂law E, ∃ s,stops P s (replicate ω) := by
  have h := (correct (scaleBoard 8 A) (cells E)).1
  rw [←replicate_law] at h
  exact (ae_map_iff (μ:=law E) measurable_replicate.aemeasurable (term_m P)).mp h

theorem simulate_correct {ε δ : ℝ} {P : Rule n m} (correct : globallyCorrect P c (8*ε) δ) :
    globallyCorrect (simulate P) c ε δ := by
  intro B E
  constructor
  · filter_upwards [pulled_termination (E:=E) correct] with ω ex
    obtain ⟨s,st⟩ := ex
    exact ⟨64*s,(simulate_stops P ω _).mpr (by simpa using st)⟩
  · have eq : error (simulate P) B ε ⊆ replicate ⁻¹' error P (scaleBoard 8 B) (8*ε) := by
      rintro ω ⟨t,first,bad⟩
      obtain ⟨eq,_⟩ := (simulate_stops P ω t).mp first.1
      let s := t/64
      have fs : firstStop (simulate P) (64*s) ω := eq ▸ first
      refine ⟨s,(simulate_first P ω s).mp fs,?_⟩
      intro good
      have advice : (simulate P).advice t (atStage (simulate P) ω t) = P.advice s (atStage P (replicate ω) s) := by
        change P.advice s (compress s (atStage (simulate P) ω t))=_
        rw [show t=64*s from eq,simulate_stage]
      exact bad (advice ▸ ((good_scale (by norm_num : (0:ℝ)<8) B ε _ _).mp good))
    apply (measure_mono (μ:=law E) eq).trans
    rw [←Measure.map_apply measurable_replicate (measurable_error P _ _),replicate_law]
    exact (correct (scaleBoard 8 B) (cells E)).2

theorem simulate_expected {ε δ : ℝ} (P : Rule n m) (correct : globallyCorrect P c (8*ε) δ)
    (E : CellLaws A c) : expected (simulate P) E = 64 * expected P (cells E) := by
  classical
  have term := pulled_termination (E:=E) correct
  have cnt : count (simulate P) =ᵐ[law E] fun ω => 64*count P (replicate ω) := by
    filter_upwards [term] with ω ex
    let s := Nat.find ex
    have fs : firstStop P s (replicate ω) := ⟨Nat.find_spec ex,fun j => Nat.find_min ex j.isLt⟩
    rw [count_eq_firstStop _ _ ((simulate_first P ω s).mpr fs),count_eq_firstStop _ _ fs]
    norm_cast
  rw [expected,lintegral_congr_ae cnt,lintegral_const_mul _ (show Measurable (fun ω : Tape n m => count P (replicate ω)) from (measurable_count P).comp measurable_replicate),
    expected,←replicate_law,lintegral_map (measurable_count P) measurable_replicate]

theorem minimax_tolerance_amplification (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) :
    minimax n m c ε δ ≤ 64*minimax n m c (8*ε) δ := by
  unfold minimax
  rw [ENNReal.mul_iInf_of_ne (by norm_num : (64:ℝ≥0∞)≠0) (by norm_num : (64:ℝ≥0∞)≠∞)]
  apply le_iInf; intro P
  apply (iInf_le _ ⟨simulate P.val,simulate_correct P.property⟩).trans
  calc
    (⨆ (B : Fin n → Fin m → ℝ) (E : CellLaws B c), expected (simulate P.val) E)
        ≤ 64*(⨆ (B : Fin n → Fin m → ℝ) (E : CellLaws B c),expected P.val E) := by
          apply iSup_le; intro B; apply iSup_le; intro E
          rw [simulate_expected P.val P.property E]
          exact mul_le_mul_left' ((le_iSup (fun F : CellLaws (scaleBoard 8 B) c => expected P.val F) (cells E)).trans
            (le_iSup (fun B => ⨆ F : CellLaws B c,expected P.val F) _)) _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.AmplifiedOracle

