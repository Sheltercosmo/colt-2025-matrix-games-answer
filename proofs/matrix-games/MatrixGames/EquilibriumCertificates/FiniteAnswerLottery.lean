import MatrixGames.EquilibriumCertificates.PrivateSeedSimulation
import MatrixGames.EquilibriumCertificates.RandomizedRuleMixtures
import MatrixGames.EquilibriumCertificates.ScreenedSampling
import Mathlib.Probability.Distributions.Uniform

/-! # Sampling a finite equilibrium list without any game observations -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def immediateRule (f : ℝ→Answer n m) (mf : Measurable f) : Rule n m where
  cell _ _ := (0,0)
  halt _ _ := true
  advice _ h := f h.1
  cell_m _ := measurable_const
  halt_m _ := measurable_const
  advice_m _ := mf.comp measurable_fst

theorem finite_lottery (G : Finset (Answer n m)) (ng : G.Nonempty) :
    ∃ P : Rule n m, ∀ (A : Fin n→Fin m→ℝ) (c : ℝ≥0) (E : CellLaws A c) (ε : ℝ),
      (∀ ω, stops P 0 ω) ∧ expected P E=0 ∧
      ((∃ x∈G, Good A ε x.1 x.2) → law E (error P A ε) ≤ ENNReal.ofReal (1-1/(G.card:ℝ))) := by
  classical
  letI : Nonempty G := ng.to_subtype
  let u := PMF.uniformOfFintype G
  obtain ⟨f,mf,hf⟩ := private_uniform_simulates u.toMeasure
  let g : ℝ→Answer n m := fun s => (f s).val
  have mg : Measurable g := measurable_subtype_coe.comp mf
  let P := immediateRule g mg
  refine ⟨P,?_⟩
  intro A c E ε
  have stopsNow (ω : Tape n m) : stops P 0 ω := rfl
  refine ⟨stopsNow,?_,?_⟩
  · have zero (ω : Tape n m) : count P ω=0 := by
      simpa using count_eq_firstStop P ω (T:=0) ⟨stopsNow ω,fun j => Fin.elim0 j⟩
    simp [expected,zero]
  · rintro ⟨x,hx,good⟩
    let y : G := ⟨x,hx⟩
    let S := {ω : Tape n m | f (ω none)=y}
    let z : Tape n m→ℝ := fun ω => ω none
    have mz : Measurable z := measurable_pi_apply _
    have ms : MeasurableSet S := (mf.comp mz) (measurableSet_singleton y)
    have prob : law E S=(G.card:ℝ≥0∞)⁻¹ := by
      change law E ((f ∘ z) ⁻¹' {y})=_
      rw [←Measure.map_apply (mf.comp mz) (measurableSet_singleton _),←Measure.map_map mf mz]
      dsimp only [z]; rw [marginal_map]
      change (seedLaw.map f) {y}=_
      rw [hf,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [u,PMF.uniformOfFintype_apply]
    have incl : error P A ε ⊆ Sᶜ := by
      rintro ω ⟨t,st,bad⟩ h
      have eq : t=0 := by
        by_contra h'
        exact st.2 ⟨0,Nat.pos_of_ne_zero h'⟩ (stopsNow ω)
      subst t
      exact bad (show Good A ε (g (ω none)).1 (g (ω none)).2 by
        change f (ω none)=y at h
        simpa [g,h,y] using good)
    refine (measure_mono incl).trans_eq ?_
    rw [measure_compl ms (measure_ne_top _ _),measure_univ,prob,ENNReal.ofReal_sub _ (by positivity),
      ENNReal.ofReal_one,one_div,ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ng))]
    simp

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

