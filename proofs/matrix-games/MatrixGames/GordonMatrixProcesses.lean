import MatrixGames.GordonGaussianInequality
import MatrixGames.GaussianAuxiliaryMargin

/-! The concrete matrix and auxiliary Gaussian processes for the one-sided
minimax problem with any deterministic offset (such as retained columns).
The auxiliary scalar belongs to the original, bilinear side. -/
namespace GameUniqueness.GordonGame
open MeasureTheory Residual GaussianCopy
open SmoothMinimax
open scoped BigOperators

variable {R C : Type*} [Fintype R] [Fintype C]

private noncomputable def aux (w : C → ℝ) (y : R → ℝ) : R ⊕ C → ℝ :=
  Sum.elim (fun i => length₂ w*y i) (fun j => length₂ y*w j)
private noncomputable def main (w : C → ℝ) (y : R → ℝ) : (R×C) ⊕ Unit → ℝ :=
  Sum.elim (fun ij => y ij.1*w ij.2) (fun _ => length₂ w*length₂ y)

private theorem gram_aux (w u : C → ℝ) (y z : R → ℝ) :
    dot (aux w y) (aux u z) =
    length₂ w*length₂ u*dot y z + length₂ y*length₂ z*dot w u := by
  simp only [dot,aux,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem gram_main (w u : C → ℝ) (y z : R → ℝ) :
    dot (main w y) (main u z) =
    dot w u*dot y z + (length₂ w*length₂ u)*(length₂ y*length₂ z) := by
  simp only [dot,main,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    Fintype.sum_unique,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _; ring
  · ring

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- A finite Gaussian minmax lower comparison for the two actual random
payoffs. Each individual mixed direction and each cap can be built into
the finite families w and y. -/
theorem matrix_auxiliary (w : I → C → ℝ) (y : J → R → ℝ) (offset : I → J → ℝ) :
    (∫ g, finiteMinMax (fun i j => offset i j +
      (∑ r, g (Sum.inl r)*(length₂ (w i)*y j r)) +
      (∑ c, g (Sum.inr c)*(length₂ (y j)*w i c))) ∂board (R ⊕ C)) ≤
    ∫ g, finiteMinMax (fun i j => offset i j +
      (∑ r, ∑ c, g (Sum.inl (r,c))*(y j r*w i c)) +
      g (Sum.inr ())* (length₂ (w i)*length₂ (y j))) ∂board ((R×C) ⊕ Unit) := by
  have h := Gordon.gaussian_minmax (fun i j => aux (w i) (y j)) (fun i j => main (w i) (y j)) offset
    (fun i j l => by rw [gram_aux,gram_main]; exact (GaussianBridge.covariance_gap_same_row ..).symm)
    (fun i j k l => by rw [gram_aux,gram_main]; exact sub_nonneg.mp (GaussianBridge.covariance_gap ..))
  simpa only [dot,aux,main,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    Fintype.sum_unique,add_assoc] using h

end GameUniqueness.GordonGame
