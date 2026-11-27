import MatrixGames.EquilibriumCertificates.EmpiricalDiscoveryGate
import MatrixGames.EquilibriumCertificates.RandomBoardCertificates

/-! # The dimension cap for rectangular discovery

The exact saddle supplies a dimension-only precision cap. For comparison
with any given certificate one can use whichever of the two is cheaper.
The smaller side counts how often its exposed cells cover the full pilot.
-/

namespace GameUniqueness.EquilibriumCertificates.DiscoveryGate
open Finset
open scoped ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {ε : ℝ} {A : MatrixData n m}

theorem capped_witness (he : 0<ε) (x : StrictAnswer A ε) :
    ∃ y : StrictAnswer A ε, mass y≤mass x ∧ mass y≤4*((n+m:ℕ):ℝ)/ε^2 := by
  let z := selectedStrict A he
  have prec := (selected_cost_bounds A he 1).2
  rw [precision_mass] at prec
  simp only [Fintype.card_fin,one_pow,one_mul] at prec
  have h := (ENNReal.ofReal_le_ofReal_iff (show 0≤((n:ℝ)+m)/ε^2 by positivity)).mp prec
  have cap : mass z≤4*((n+m:ℕ):ℝ)/ε^2 := by
    push_cast
    rw [mul_div_assoc]
    dsimp [z]; linarith
  rcases le_total (mass x) (mass z) with h|h
  · exact ⟨x,le_rfl,h.trans cap⟩
  · exact ⟨z,h,cap⟩

private theorem support_size {I : Type} [Fintype I] {p : I→ℝ} (hp : IsStrategy p) : 1≤(support p).card := by
  classical
  apply Finset.card_pos.mpr
  by_contra! hn
  have h i : p i=0 := le_antisymm (le_of_not_gt fun g => hn ⟨i,by simpa [support] using g⟩) (hp.1 i)
  have eq := hp.2; simp [h] at eq

theorem cells_le_short_side_footprint (x : StrictAnswer A ε) : n*m≤min n m*footprint x := by
  have bound := cellCount_mono (support_size x.rowStrategy) (support_size x.colStrategy)
    (Finset.card_le_univ _) (Finset.card_le_univ _)
  change cellCount (Fintype.card (Fin n)) (Fintype.card (Fin m)) 1 1 ≤ footprint x at bound
  simp only [Fintype.card_fin,cellCount,mul_one] at bound
  have hn := NeZero.pos n
  have hm := NeZero.pos m
  rcases le_total n m with h|h
  · rw [min_eq_left h]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [min_eq_right h,Nat.mul_comm n m]
    exact Nat.mul_le_mul_left _ (by omega)

end
end GameUniqueness.EquilibriumCertificates.DiscoveryGate
