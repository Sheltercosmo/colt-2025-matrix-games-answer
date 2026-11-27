import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped Finset symmDiff
namespace GameUniqueness
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def maskBall (center : Finset ι) (d : ℕ) : Finset (Finset ι) :=
  Finset.univ.filter (fun J => (J ∆ center).card ≤ d)

theorem mask_weight_bound (center : Finset ι) (d : ℕ) {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ((maskBall center d).card : ℝ) * x^d ≤ (1+x)^(Fintype.card ι) := by
  classical
  let small := (Finset.univ : Finset ι).powerset.filter (fun J => J.card ≤ d)
  have hinj : (maskBall center d).card ≤ small.card := by
    apply Finset.card_le_card_of_injOn (fun J => J ∆ center)
    · intro J h
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        (Finset.mem_filter.mp h).2⟩
    · intro J _ K _ h
      simpa using congrArg (fun z => z ∆ center) h
  calc
    _ ≤ (small.card : ℝ)*x^d := mul_le_mul_of_nonneg_right (by exact_mod_cast hinj) (by positivity)
    _ = ∑ J ∈ small, x^d := by simp
    _ ≤ ∑ J ∈ small, x^J.card := Finset.sum_le_sum fun J hJ =>
      pow_le_pow_of_le_one hx.le h1 (Finset.mem_filter.mp hJ).2
    _ ≤ ∑ J ∈ (Finset.univ : Finset ι).powerset, x^J.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1+x)^(Fintype.card ι) := by
      rw [Finset.sum_powerset_apply_card, add_comm 1 x, add_pow]
      simp [nsmul_eq_mul, mul_comm]

/-- With any prescribed positive exponential rate one can uniformly choose a
positive relative Hamming radius, independent of dimension and center. -/
theorem small_entropy (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ (n d : ℕ) (center : Finset (Fin n)), (d : ℝ) ≤ δ*n →
      ((maskBall center d).card : ℝ) ≤ Real.exp (ρ*n) := by
  let x := min (1/2 : ℝ) (ρ/2)
  have hx : 0 < x := lt_min (by norm_num) (half_pos hρ)
  have hsmall : x ≤ ρ / 2 := min_le_right _ _
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let l := -Real.log x
  have hl : 0 < l := neg_pos.mpr (Real.log_neg hx hx1)
  let δ := (ρ/2) / l
  refine ⟨δ,div_pos (half_pos hρ) hl,?_⟩
  intro n d center hd
  have h := mask_weight_bound center d hx hx1.le
  rw [Fintype.card_fin] at h
  have j : (1+x)^n ≤ Real.exp (x*n) := by
    rw [mul_comm x, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
  have cost : (d : ℝ) * l ≤ (ρ/2)*n := calc
    _ ≤ (δ*n)*l := mul_le_mul_of_nonneg_right hd hl.le
    _ = _ := by dsimp [δ]; field_simp [hl.ne']; ring
  have a : x^d = Real.exp (-(d*l)) := by
    dsimp [l]
    rw [← Real.exp_log hx, ← Real.exp_nat_mul]
    simp
  have toExp := (h.trans j)
  rw [a] at toExp
  have restore := mul_le_mul_of_nonneg_right toExp (Real.exp_pos ((d:ℝ)*l)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at restore
  apply restore.trans (Real.exp_le_exp.mpr ?_)
  have tmp := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n)
  exact (add_le_add tmp cost).trans_eq (by ring)

end GameUniqueness
