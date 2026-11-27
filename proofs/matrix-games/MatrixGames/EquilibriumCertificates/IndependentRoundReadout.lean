import MatrixGames.EquilibriumCertificates.RenewalRule
import MatrixGames.EquilibriumCertificates.ScreenedSampling
import Mathlib.Probability.Distributions.Uniform

/-! # Choosing a terminal report independently of all data used to construct it -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RoundReadout
open MeasureTheory ProbabilityTheory Set Renewal RenewalRule
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m K : ℕ} [NeZero K]

private def index : ℝ → Fin K := (private_uniform_simulates (PMF.uniformOfFintype (Fin K)).toMeasure).choose
private theorem index_m : Measurable (index (K:=K)) := (private_uniform_simulates (PMF.uniformOfFintype (Fin K)).toMeasure).choose_spec.1
private theorem index_mass (i : Fin K) : seedLaw (index ⁻¹' {i})=(K:ℝ≥0∞)⁻¹ := by
  have h := (private_uniform_simulates (PMF.uniformOfFintype (Fin K)).toMeasure).choose_spec.2
  rw [←Measure.map_apply index_m (measurableSet_singleton i)]
  change (seedLaw.map (private_uniform_simulates (PMF.uniformOfFintype (Fin K)).toMeasure).choose) {i}=_
  rw [h,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,Fintype.card_fin]

variable (P : Rule n m) (H : ℕ) (f : Fin K → Past → Answer n m) (mf : ∀ i,Measurable (f i))

private def internal := restart P H Set.univ MeasurableSet.univ (fun _ => (0:Answer n m)) measurable_const

def policy : Rule n m where
  cell := (internal P H).cell
  halt t _ := decide (t=H)
  advice _ h := f (index (seeds h.1 1)) (view H 0 H h)
  cell_m := (internal P H).cell_m
  halt_m _ := measurable_const
  advice_m _ := (measurable_from_prod_countable (f:=fun z : Past × Fin K => f z.2 z.1) mf).comp
    ((view_m H 0 H).prodMk (index_m.comp ((seeds_m.eval (a:=1)).comp measurable_fst)))

local notation "Q" => policy P H f mf

private theorem same (ω : Tape n m) (t : ℕ) : atStage Q ω t=atStage (internal P H) ω t := by
  have h (j : ℕ) : history Q ω j=history (internal P H) ω j := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [history,ih]; rfl
  unfold atStage; rw [h]

theorem fixed_first (ω : Tape n m) : firstStop Q H ω := by
  refine ⟨by simp [stops,policy],?_⟩
  intro j hj
  exact (Nat.ne_of_lt j.isLt) (of_decide_eq_true hj)

theorem cost {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) : expected Q E=H := by
  have eq : count Q = fun _ => (H:ℝ≥0∞) := funext fun ω => count_eq_firstStop _ _ (fixed_first P H f mf ω)
  simp [expected,eq]

theorem averaged_error {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) (ε : ℝ) (hp : 0<H) :
    law E (error Q A ε) ≤ (K:ℝ≥0∞)⁻¹ * ∑ i : Fin K,law E {ω | let y:=f i (atStage P ω H); ¬Good A ε y.1 y.2} := by
  classical
  let B i := {h : Past | ¬Good A ε (f i h).1 (f i h).2}
  have mB i : MeasurableSet (B i) := (measurable_good A ε (mf i).fst (mf i).snd).compl
  let J (i : Fin K) := {h : Past | index h.1=i}
  have mJ i : MeasurableSet (J i) := (index_m.comp measurable_fst) (measurableSet_singleton i)
  have proj i : law E ((fun ω => atStage P ω H) ⁻¹' J i)=(K:ℝ≥0∞)⁻¹ := by
    change law E ((fun ω : Tape n m => ω none) ⁻¹' (index ⁻¹' {i}))=_
    rw [←Measure.map_apply (measurable_pi_apply (none : Index n m) : Measurable (fun ω : Tape n m => ω none)) (index_m (measurableSet_singleton i)),marginal_map]
    exact index_mass _
  let F (i : Fin K) := {ω : Tape n m | record P (H:=H) 0 ω∈B i ∧ record P (H:=H) 1 ω∈J i}
  have joint (i : Fin K) : law E (F i)=law E ((fun ω => atStage P ω H) ⁻¹' B i)*(K:ℝ≥0∞)⁻¹ := by
    let S (t : Fin 2) := if t=0 then B i else J i
    have ms t : MeasurableSet (S t) := by unfold S; split <;> first | exact mB _ | exact mJ _
    have e := record_box P (H:=H) E 2 S ms
    simpa only [Fin.forall_fin_two,Fin.prod_univ_two,S,if_pos rfl,Fin.isValue,one_ne_zero,if_neg,Fin.val_zero,Fin.val_one,ite_true,ite_false,proj] using e
  have sub : error Q A ε ⊆ ⋃ i,F i := by
    intro ω h
    obtain ⟨t,⟨stop,_⟩,wrong⟩ := h
    have e : t=H := of_decide_eq_true stop
    subst t
    let i : Fin K := index (seeds (ω none) 1)
    refine mem_iUnion.mpr ⟨i,?_,rfl⟩
    have rec : view H 0 H (atStage Q ω H)=record P (H:=H) 0 ω := by
      rw [same]; simpa only [Nat.zero_add,Nat.one_mul] using
        record_eq P Set.univ MeasurableSet.univ (fun _ => (0:Answer n m)) measurable_const hp 0 ω
    change ¬Good A ε (f i (view H 0 H (atStage Q ω H))).1 (f i (view H 0 H (atStage Q ω H))).2 at wrong
    rw [rec] at wrong; exact wrong
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans_eq ?_)
  simp_rw [joint]; rw [←Finset.sum_mul,mul_comm]; rfl

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RoundReadout
