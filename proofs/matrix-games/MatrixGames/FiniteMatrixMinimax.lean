import MatrixGames.SaddleUniquenessGeometry
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.Lattice

/-! Existence of an exact saddle point for a finite real matrix game. -/
namespace GameUniqueness
open Set
open scoped BigOperators

variable {R C : Type*} [Fintype R] [Fintype C]

private theorem functional_expansion [DecidableEq R] (f : (R → ℝ) →L[ℝ] ℝ) (x : R → ℝ) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : R → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [hx]
  simp

/-- Von Neumann minimax in guarantee form. Both players attain the same
value. Action sets only need to be finite and nonempty. -/
theorem exists_saddle [Nonempty R] [Nonempty C] (A : Matrix R C ℝ) :
    ∃ v p q, RowOptimalAt A v p ∧ ColOptimalAt A v q := by
  classical
  let L := Matrix.mulVecLin A
  let worst := fun q : C → ℝ => Finset.univ.sup' Finset.univ_nonempty (rowPay A q)
  have hwc : Continuous worst := Continuous.finset_sup'_apply _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  let j₀ := Classical.arbitrary C
  have hn : (stdSimplex ℝ C).Nonempty := ⟨_, single_mem_stdSimplex ℝ j₀⟩
  obtain ⟨q, hq, hmin⟩ := (isCompact_stdSimplex C).exists_isMinOn hn hwc.continuousOn
  let v := worst q
  let D : Set (R → ℝ) := Set.univ.pi fun _ => Iio v
  let T := L '' (stdSimplex ℝ C)
  have hD : Convex ℝ D := convex_pi fun _ _ => convex_Iio _
  have hO : IsOpen D := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)
  have hT : Convex ℝ T := (convex_stdSimplex ℝ C).linear_image L
  have hdis : Disjoint D T := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    have hlt : worst z < v := (Finset.sup'_lt_iff _).mpr (fun i _ => hx i (mem_univ _))
    exact (not_le_of_gt hlt) (hmin hz)
  obtain ⟨f, u, hfD, hfT⟩ := geometric_hahn_banach_open hD hO hT hdis
  have hclosed : closure D ⊆ {x | f x ≤ u} :=
    closure_minimal (fun x hx => (hfD x hx).le) (isClosed_le f.continuous continuous_const)
  have hbound (x : R → ℝ) (hx : ∀ i, x i ≤ v) : f x ≤ u := by
    apply hclosed
    simp only [D, closure_pi_set, closure_Iio, Set.mem_univ_pi, Set.mem_Iic]
    exact hx
  let w := fun i : R => f (Pi.single i 1)
  let b : R → ℝ := fun _ => v
  have hb : f b ≤ u := hbound b (fun _ => le_rfl)
  have hw (i : R) : 0 ≤ w i := by
    apply le_of_not_gt
    intro hneg
    let d := (u - f b + 1) / (-w i)
    have hd : 0 ≤ d := div_nonneg (by linarith) (by linarith)
    have hh := hbound (b - d • (Pi.single i 1 : R → ℝ)) (fun j => by
      change v - d * (Pi.single i 1 : R → ℝ) j ≤ v
      have : 0 ≤ (Pi.single i 1 : R → ℝ) j := by
        by_cases h : j = i <;> simp [Pi.single_apply, h]
      linarith [mul_nonneg hd this])
    rw [map_sub, map_smul] at hh
    change f b - d * w i ≤ u at hh
    have heq : d * (-w i) = u - f b + 1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have col_lower (j : C) : u ≤ f (fun i => A i j) := by
    apply hfT
    refine ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, ?_⟩
    exact Matrix.mulVec_single_one A j
  let S := ∑ i, w i
  have hS : 0 < S := by
    apply lt_of_not_ge
    intro hnS
    have hzero (i : R) : w i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ i)).trans hnS) (hw i)
    have hfzero (x : R → ℝ) : f x = 0 := by
      rw [functional_expansion]
      change (∑ i, x i * w i) = 0
      simp [hzero]
    have hlo := hfD (fun _ => v - 1) (fun i _ => by change v - 1 < v; linarith)
    have hup := col_lower j₀
    rw [hfzero] at hlo hup
    exact (not_le_of_gt hlo) hup
  have hbas : f b = v * S := by
    rw [functional_expansion, Finset.mul_sum]
  refine ⟨v, (fun i => w i / S), q, ⟨⟨fun i => div_nonneg (hw i) hS.le, ?_⟩, ?_⟩,
    ⟨hq, fun i => Finset.le_sup' _ (Finset.mem_univ i)⟩⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  · intro j
    have hh := hb.trans (col_lower j)
    rw [hbas, functional_expansion] at hh
    change v * S ≤ ∑ i, A i j * w i at hh
    calc
      v ≤ (∑ i, A i j * w i) / S := (le_div_iff₀ hS).mpr hh
      _ = colPay A (fun i => w i / S) j := by
        unfold colPay
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_unique_saddle_of_general_position [Nonempty R] [Nonempty C]
    (A : Matrix R C ℝ) (hA : AffineGeneralPosition A)
    (hD : AffineGeneralPosition (dual A)) : ∃ v, BothUniqueAt A v := by
  obtain ⟨v, p, q, hp, hq⟩ := exists_saddle A
  exact ⟨v, unique_of_affine_general_position hA hD ⟨p, hp⟩ ⟨q, hq⟩⟩

end GameUniqueness
