import MatrixGames.ColumnSignRegularization
import MatrixGames.HeavyShellCover

/-! Exponentially likely column regularization for the original iid board
of any symmetric square-integrable payoff distribution. -/
namespace GameUniqueness.ColumnSignRegularization
open MeasureTheory Set Finset Real ActualDeletion

theorem good_tail {N : ℕ} (hn : 0<N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    (law μ N N).real (HeavyShellCover.good N 16 (4*(3+∫ x : ℝ,x^2 ∂μ)))ᶜ ≤ 2*exp (-(N:ℝ)/2) := by
  let X := {A : Flat N N | ∃ b, 16*(N:ℝ) < ‖signedSum A b‖}
  let Y := {A : Flat N N | (4*(3+∫ x : ℝ,x^2 ∂μ))^N < ∏ j, (profile A j:ℝ)}
  have sub : (HeavyShellCover.good N 16 (4*(3+∫ x : ℝ,x^2 ∂μ)))ᶜ ⊆ X∪Y := by
    intro A h
    by_contra! fail
    have hx : A ∉ X := fun ha => fail (Or.inl ha)
    have hy : A ∉ Y := fun ha => fail (Or.inr ha)
    apply h
    refine ⟨profile A,fun j => scale_pos (fun i => A (i,j)),le_of_not_gt hy,?_⟩
    exact submatrix A (fun b => le_of_not_gt fun hit => hx ⟨b,hit⟩)
  have sum := (measureReal_mono (μ:=law μ N N) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (signed_tail hn μ sym) (profile_tail hn μ h₂)))
  apply sum.trans
  have lo : (1/4:ℝ)≤exp (-1/2) := by linarith only [add_one_le_exp (-1/2:ℝ)]
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) lo N
  rw [←exp_nat_mul,show (N:ℝ)*(-1/2)= -N/2 by ring] at l
  have r := exp_le_exp.mpr (show -(N:ℝ)≤ -N/2 by linarith only [show 0≤(N:ℝ) by positivity])
  linarith only [r,l]

end GameUniqueness.ColumnSignRegularization
