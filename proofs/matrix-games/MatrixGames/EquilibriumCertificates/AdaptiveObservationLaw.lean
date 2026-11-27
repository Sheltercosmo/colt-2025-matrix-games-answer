import MatrixGames.EquilibriumCertificates.AdaptiveExperiment

/-! The adaptive observation at a fixed stage, on the actual countable product tape.
Past decisions may depend on all earlier queried payoffs and a private seed. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

private noncomputable def pastIndices (n m t : ℕ) : Finset (Index n m) :=
  insert none (((Finset.range t) ×ˢ (Finset.univ : Finset (Cell n m))).image some)

private theorem some_mem_past (t k : ℕ) (a : Cell n m) :
    some (k,a) ∈ pastIndices n m t ↔ k < t := by simp [pastIndices]

private noncomputable def extendPast (t : ℕ) (v : (i : pastIndices n m t) → ℝ) :
    Tape n m := fun i => if hi : i ∈ pastIndices n m t then v ⟨i,hi⟩ else 0

private theorem measurable_extend (t : ℕ) :
    Measurable (extendPast (n:=n) (m:=m) t) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i ∈ pastIndices n m t
  · simpa [extendPast,hi] using (measurable_pi_apply (⟨i,hi⟩ : pastIndices n m t))
  · simp [extendPast,hi,measurable_const]

private theorem stage_ext (P : Rule n m) (u t : ℕ) (ht : u ≤ t) (ω ν : Tape n m)
    (h : ∀ i ∈ pastIndices n m t, ω i = ν i) :
    atStage P ω u = atStage P ν u := by
  have seed := h none (by simp [pastIndices])
  have hist (k : ℕ) (hk : k ≤ t) : history P ω k = history P ν k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hpre := ih (by omega)
      unfold history
      rw [seed,hpre]
      dsimp only
      rw [h _ ((some_mem_past t k _).mpr (by omega))]
  exact Prod.ext seed (hist u ht)

theorem past_independent_fresh (P : Rule n m) (E : CellLaws A c) (t : ℕ) (a : Cell n m) :
    IndepFun (fun ω => atStage P ω t) (fun ω => ω (some (t,a))) (law E) := by
  classical
  let S := pastIndices n m t
  let i₀ : Index n m := some (t,a)
  let T := ({i₀} : Finset (Index n m))
  have dis : Disjoint S T := by simpa [S,T,i₀] using (show some (t,a) ∉ pastIndices n m t by
    simp [some_mem_past])
  have hi := iIndepFun.indepFun_finset S T dis (independent_coordinates E)
    (fun i => measurable_pi_apply i)
  let f := fun v : (i:S) → ℝ => atStage P (extendPast t v) t
  let g := fun v : (i:T) → ℝ => v ⟨i₀,Finset.mem_singleton_self _⟩
  have hf : Measurable f := (measurable_atStage P t).comp (measurable_extend t)
  have hg : Measurable g := measurable_pi_apply _
  have hh := hi.comp hf hg
  have eq : (fun ω : Tape n m => f (fun i:S => ω i)) = fun ω => atStage P ω t := by
    funext ω
    apply stage_ext P t t le_rfl
    intro i h
    simp [extendPast,h]
  change IndepFun (fun ω : Tape n m => f (fun i:S => ω i)) (fun ω => ω (some (t,a))) (law E) at hh
  rwa [eq] at hh

/-- Every finite future observation window is independent of the full observable
history at its start. The selected future coordinates may repeat. -/
theorem past_independent_window {ι : Type*} [Fintype ι] (P : Rule n m)
    (E : CellLaws A c) (t : ℕ) (s : ι → ℕ) (a : ι → Cell n m) (future : ∀ i, t ≤ s i) :
    IndepFun (fun ω => atStage P ω t) (fun ω i => ω (some (s i,a i))) (law E) := by
  classical
  let S := pastIndices n m t
  let ix := fun i => (some (s i,a i) : Index n m)
  let T := Finset.univ.image ix
  have mem (i : ι) : ix i ∈ T := Finset.mem_image_of_mem ix (Finset.mem_univ i)
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj'
    exact (Nat.not_lt.mpr (future i)) ((some_mem_past _ _ _).mp hj)
  have hi := iIndepFun.indepFun_finset S T dis (independent_coordinates E)
    (fun i => measurable_pi_apply i)
  let f := fun v : (i:S) → ℝ => atStage P (extendPast t v) t
  let g := fun (v : (i:T) → ℝ) i => v ⟨ix i,mem i⟩
  have hf : Measurable f := (measurable_atStage P t).comp (measurable_extend t)
  have hg : Measurable g := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hh := hi.comp hf hg
  have eq : (fun ω : Tape n m => f (fun i:S => ω i)) = fun ω => atStage P ω t := by
    funext ω
    apply stage_ext P t t le_rfl
    intro i h
    simp [extendPast,h]
  change IndepFun (fun ω : Tape n m => f (fun i:S => ω i)) (fun ω i => ω (some (s i,a i))) (law E) at hh
  rwa [eq] at hh

theorem fixed_cell_joint_law (P : Rule n m) (E : CellLaws A c) (t : ℕ) (a : Cell n m) :
    (law E).map (fun ω => (atStage P ω t, ω (some (t,a)))) =
      ((law E).map (fun ω => atStage P ω t)).prod (E.marginal a) := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_atStage P t).aemeasurable (measurable_pi_apply (some (t,a))).aemeasurable).mp
    (past_independent_fresh P E t a)
  rw [marginal_map] at h
  exact h

noncomputable def observation (P : Rule n m) (t : ℕ) (ω : Tape n m) : ℝ :=
  ω (some (t,P.cell t (atStage P ω t)))

/-- On a history event selecting cell a, the next response has exactly that
cell's law, independently of how the rule chose the action. -/
theorem selected_observation_probability (P : Rule n m) (E : CellLaws A c) (t : ℕ)
    (a : Cell n m) {S : Set Past} {B : Set ℝ} (hS : MeasurableSet S) (hB : MeasurableSet B) :
    (law E) {ω | atStage P ω t ∈ S ∧ P.cell t (atStage P ω t) = a ∧ observation P t ω ∈ B} =
    (law E) {ω | atStage P ω t ∈ S ∧ P.cell t (atStage P ω t) = a} * E.marginal a B := by
  let H := S ∩ P.cell t ⁻¹' {a}
  have hm : MeasurableSet H := hS.inter ((P.cell_m t) (measurableSet_singleton a))
  have ind := (past_independent_fresh P E t a).measure_inter_preimage_eq_mul H B hm hB
  have marg : (law E) ((fun ω : Tape n m => ω (some (t,a))) ⁻¹' B) = E.marginal a B := by
    rw [← Measure.map_apply (measurable_pi_apply (some (t,a) : Index n m)) hB, marginal_map]
    rfl
  rw [marg] at ind
  convert ind using 2
  ext ω
  constructor
  · rintro ⟨s,ha,y⟩
    exact ⟨⟨s,ha⟩, by simpa [observation,ha] using y⟩
  · rintro ⟨⟨s,ha⟩,y⟩
    exact ⟨s,ha,by simpa [observation,show P.cell t (atStage P ω t) = a from ha] using y⟩

/-- Integrate the next payoff by first fixing the public history and then drawing
from the selected marginal. This is the transition used by likelihood arguments. -/
theorem integrate_observation (P : Rule n m) (E : CellLaws A c) (t : ℕ)
    (f : Past × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (atStage P ω t, observation P t ω) ∂law E) =
      ∫⁻ h, ∫⁻ y, f (h,y) ∂E.marginal (P.cell t h)
        ∂(law E).map (fun ω => atStage P ω t) := by
  classical
  let U := (law E).map (fun ω => atStage P ω t)
  let F (a : Cell n m) (z : Past × ℝ) := if P.cell t z.1 = a then f z else 0
  have hm (a : Cell n m) : Measurable (F a) :=
    hf.ite (((P.cell_m t).comp measurable_fst) (measurableSet_singleton a)) measurable_const
  have hj (a : Cell n m) : Measurable (fun ω : Tape n m => (atStage P ω t, ω (some (t,a)))) :=
    (measurable_atStage P t).prodMk (measurable_pi_apply _)
  have part (a : Cell n m) :
      (∫⁻ ω, F a (atStage P ω t,ω (some (t,a))) ∂law E) =
        ∫⁻ h, ∫⁻ y, F a (h,y) ∂E.marginal a ∂U := by
    letI := E.probability a
    rw [← lintegral_map (hm a) (hj a), fixed_cell_joint_law, lintegral_prod _ (hm a).aemeasurable]
  calc
    _ = ∫⁻ ω, ∑ a : Cell n m, F a (atStage P ω t,ω (some (t,a))) ∂law E := by
      apply lintegral_congr
      intro ω
      simp [F, observation]
    _ = ∑ a : Cell n m, ∫⁻ ω, F a (atStage P ω t,ω (some (t,a))) ∂law E :=
      lintegral_finset_sum _ fun a _ => (hm a).comp (hj a)
    _ = ∑ a : Cell n m, ∫⁻ h, ∫⁻ y, F a (h,y) ∂E.marginal a ∂U := by
      simp_rw [part]
    _ = ∫⁻ h, ∑ a : Cell n m, ∫⁻ y, F a (h,y) ∂E.marginal a ∂U := by
      symm
      apply lintegral_finset_sum
      intro a _
      letI := E.probability a
      exact (hm a).lintegral_prod_right'
    _ = _ := by
      apply lintegral_congr
      intro h
      rw [Finset.sum_eq_single (P.cell t h)]
      · simp [F,U]
      · intro b _ hb
        simp [F,Ne.symm hb]
      · simp

def appendObservation (t : ℕ) (h : Past) (y : ℝ) : Past := (h.1,Function.update h.2 t y)

theorem measurable_append (t : ℕ) : Measurable (fun z : Past × ℝ => appendObservation t z.1 z.2) := by
  apply Measurable.prodMk (measurable_fst.comp measurable_fst)
  refine measurable_pi_lambda _ fun i => ?_
  by_cases eq : i = t
  · subst i
    simpa [Function.update] using (measurable_snd : Measurable (Prod.snd : Past × ℝ → ℝ))
  · simpa [appendObservation,Function.update_of_ne eq] using
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

theorem stage_lintegral (P : Rule n m) (E : CellLaws A c) (t : ℕ)
    (f : Past → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (atStage P ω (t+1)) ∂law E) =
      ∫⁻ h, ∫⁻ y, f (appendObservation t h y) ∂E.marginal (P.cell t h)
        ∂(law E).map (fun ω => atStage P ω t) :=
  integrate_observation P E t _ (hf.comp (measurable_append t))

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
