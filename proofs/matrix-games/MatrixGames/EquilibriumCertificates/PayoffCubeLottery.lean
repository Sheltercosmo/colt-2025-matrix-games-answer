import MatrixGames.EquilibriumCertificates.SequentialPayoffCubeTest
import MatrixGames.EquilibriumCertificates.FiniteAnswerLottery
import MatrixGames.EquilibriumCertificates.CappedSampling
import MatrixGames.EquilibriumCertificates.EquilibriumCubeCover

/-! # A zero-observation lottery and a rare sequential test

The frequent branch samples a finite list. The other branch tests the entire
payoff cube and switches to a fresh empirical solver at a deterministic
deadline. The private seed is rescaled on each branch.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.CubeTest
open Real MeasureTheory Set CommonAnswer
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {r ε a : ℝ} {c : ℝ≥0}

theorem lottery_cost (A : Fin n→Fin m→ℝ) (G : Finset (Answer n m)) (hr : 0<r) (hc : 0<c) (he : 0<ε)
    (ha : 0<a) (small : a≤1/4) (size : (2*a)*(G.card:ℝ)≤1)
    (cover : ∀ B : Fin n→Fin m→ℝ, cube A r B → ∃ x∈G, Good B ε x.1 x.2) :
    pointwise A c ε (1-a) ≤ ENNReal.ofReal (8*a*(n:ℝ)*m*(batch n m r c)) := by
  classical
  obtain ⟨x,hx,_⟩ := cover A (by intro i j; simpa using hr.le)
  obtain ⟨Q,lottery⟩ := finite_lottery G ⟨x,hx⟩
  let k := batch n m r c
  let H := n*m*k
  let P := partialRule A r k x
  obtain ⟨N,hh⟩ := exists_nat_gt (8*(c:ℝ)*log (2*n*m/(1/4))/ε^2)
  let t := N+1
  have tp : 0<t := Nat.succ_pos _
  have budget : 8*(c:ℝ)*log (2*n*m/(1/4))≤(t:ℝ)*ε^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos he)).mp; dsimp [t]; push_cast; linarith
  let R := cappedSweep P t
  let L := mixRule (2*a) R Q
  have wpos : 0<2*a := by linarith
  have wlt : 2*a<1 := by linarith
  have correct : globallyCorrect L c ε (1-a) := by
    intro B E
    obtain ⟨qstop,_,qerr⟩ := lottery B c E ε
    have nstop : ∀ᵐ ω ∂law E, ∃ t, stops Q t ω := ae_of_all _ (fun ω => ⟨0,qstop ω⟩)
    have any (S : Rule n m) : law E (error S B ε)≤ENNReal.ofReal 1 := by rw [ENNReal.ofReal_one]; exact prob_le_one
    have runstop := (cappedSweep_correct_at P tp he (by norm_num : 0≤(1:ℝ))
      (by norm_num : 0<(1/4:ℝ)) hc E (any P) budget).1
    by_cases inside : cube A r B
    · have cardpos : 0<(G.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)
      have β := qerr (cover B inside)
      have compare : 1-1/(G.card:ℝ)≤1-2*a :=
        sub_le_sub_left ((le_div_iff₀ cardpos).mpr size) _
      have valid := mixed_correct_at E ⟨runstop,any R⟩
        ⟨nstop,β.trans (ENNReal.ofReal_le_ofReal compare)⟩ (by norm_num) (by linarith : 0≤1-2*a) wpos wlt
      refine ⟨valid.1,valid.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      nlinarith [mul_nonneg ha.le (show 0≤1-4*a by linarith)]
    · have ok := cappedSweep_correct_at P tp he (by norm_num : 0≤(1/4:ℝ))
        (by norm_num : 0<(1/4:ℝ)) hc E (outside_error A x hr hc E inside ε) budget
      have valid := mixed_correct_at E ok ⟨nstop,any Q⟩ (by norm_num) (by norm_num) wpos wlt
      exact ⟨valid.1,valid.2.trans_eq (by congr 1; ring)⟩
  apply pointwise_le correct
  intro E
  change expected (mixRule (2*a) R Q) E≤_
  rw [mixed_expected _ _ wpos wlt,(lottery A c E ε).2.1,mul_zero,add_zero]
  have cost := (cappedSweep_expected P tp E).trans (mul_le_mul_left' ((min_le_left _ _).trans
    (center_expected A x hr hc E)) 2)
  refine (mul_le_mul_left' cost _).trans_eq ?_
  rw [show 8*a*(n:ℝ)*m*(k:ℝ)=2*a*(2*(2*(n*m*k:ℕ))) by push_cast; ring,
    ENNReal.ofReal_mul wpos.le]
  congr 1
  rw [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
  norm_cast
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.CubeTest

