import MatrixGames.EquilibriumCertificates.LatticeEncoderTransfer
import MatrixGames.EquilibriumCertificates.FiniteFeedbackRisk

/-! # A finite-prior lattice certificate implements a learner on every original board -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Topology FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m H : ℕ} [NeZero n] [NeZero m]

theorem horizon_fallback_expected (D : Implementation n m H ℤ (GamePlan n m)) (prog : D.program=planProgram H)
    (present : ∀ q x,D.encoder.symbol q x≠none) (hp : 0<H) (k : ℕ)
    {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    expected (learner D k) E ≤ (1+(sweepLength n m k:ℝ≥0∞)/H)*(∫⁻ w,(↑(result D w).1:ℝ≥0∞) ∂law E) := by
  have H0 : (H:ℝ≥0∞)≠0 := by exact_mod_cast hp.ne'
  have Hf : (H:ℝ≥0∞)≠⊤ := by finiteness
  have positive : 1≤1+(sweepLength n m k:ℝ≥0∞)/H := le_self_add
  have finite : 1+(sweepLength n m k:ℝ≥0∞)/H≠⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.div_lt_top (by finiteness) H0 |>.ne⟩
  rw [expected,←lintegral_const_mul' _ _ finite]
  apply lintegral_mono
  intro w
  rw [learner_count]
  cases out : (result D w).2 with
  | some x =>
    simp only [chargedTime,out,Option.isNone_some,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact le_mul_of_one_le_left' positive
  | none =>
    have clock : (result D w).1=H := by
      unfold result at out ⊢
      rw [prog,planProgram_record] at out ⊢
      simpa using unresolved_uses_horizon _ _ H [] (fun t q h => by
        have small : t<H := by simpa using h
        simpa [extend,small,bins] using present q (w (some (t,q)),(D.decode (w none)).1 (⟨t,small⟩,q))) out
    simp only [chargedTime,out,Option.isNone_none,ite_true,clock,Nat.cast_add,add_mul,one_mul,ENNReal.div_mul_cancel H0 Hf,le_refl]

/-- One rule realizes the lattice budget on the full original parameter space.
A deferred run pays a fresh empirical sweep only after expending its entire horizon. -/
theorem implement_lattice_budget {Θ : Type} (G : Θ→BinnedGame n m) (enc : RandomizedEncoder n m (Option ℤ))
    (present : ∀ q x,enc.symbol q x≠none) (hp : 0<H) {c : ℝ≥0} {ε β γ r : ℝ} (hc : 0<c)
    (he : 0<ε) (hg : 0<γ) {k : ℕ} (kp : 0<k) (sweep : 8*(c:ℝ)*Real.log (2*n*m/γ) ≤ (k:ℝ)*ε^2)
    (t : (Fin n→Fin m→ℝ)→ℝ) {d : ℝ≥0∞}
    (cover : ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c), ∃ i,(G i).board=A ∧
      ∀ q,TestBound (symbolLaw enc E q) (optionBins ((G i).experiment ε) q) d)
    (cert : feasible (fun i => (G i).experiment ε) (fun i => t (G i).board) H r β) :
    ∃ P : Rule n m, (∀ w,∃ u,firstStop P u w) ∧ ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c),
      law E (error P A ε)≤ ENNReal.ofReal β + Fintype.card (Slots n m H)*d + ENNReal.ofReal γ ∧
      expected P E ≤ (1+(sweepLength n m k:ℝ≥0∞)/H)*(ENNReal.ofReal (r*t A)+H*(Fintype.card (Slots n m H)*d)) := by
  obtain ⟨p,charge⟩ := cert
  obtain ⟨D,encoder,prog,dist⟩ := realize_lattice_plan enc H p
  refine ⟨learner D k,fun w => ⟨_,first_at_charge D k w⟩,?_⟩
  intro A E
  obtain ⟨i,same,matchLaw⟩ := cover A E
  have transfer := transfer_lattice_record enc H hp p D prog E (G i) same ε matchLaw (dist A c E)
  obtain ⟨cost,err⟩ := charge i
  dsimp only at cost
  rw [same] at cost
  exact ⟨(risk_le D kp E he hg hc sweep).trans (add_le_add_right (transfer.1.trans (add_le_add_right err _)) _),
    (horizon_fallback_expected D prog (encoder ▸ present) hp k E).trans
      (mul_le_mul_left' (transfer.2.trans (add_le_add_right cost _)) _)⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
