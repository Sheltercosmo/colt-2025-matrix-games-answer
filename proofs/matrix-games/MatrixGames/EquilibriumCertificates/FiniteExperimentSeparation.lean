import MatrixGames.EquilibriumCertificates.FiniteExperimentGeometry
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! # Nonnegative price certificates for simultaneous statistical constraints -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Set Finset
open scoped BigOperators
noncomputable section
variable {I Q Y X F : Type*} [Fintype I] [Fintype Q] [Fintype Y] [Fintype X] [Fintype F]

/-- A compact attainable risk set misses a closed upper-budget constraint
exactly when a nonnegative linear combination of its risks separates it.
Strict separation holds at every infeasible finite threshold. -/
theorem price_separation {K : Set (I→ℝ)} (cv : Convex ℝ K) (compact : IsCompact K)
    (z : I→ℝ) (impossible : ∀ x∈K, ¬x≤z) :
    ∃ w : I→ℝ, (∀ i,0≤w i) ∧ ∀ x∈K,price w z<price w x := by
  classical
  have disj : Disjoint (Iic z) K := Set.disjoint_left.mpr fun x hx hk => impossible x hk hx
  obtain ⟨f,u,v,lo,gap,hi⟩ := geometric_hahn_banach_closed_compact (convex_Iic z) isClosed_Iic cv compact disj
  let basis (i : I) : I→ℝ := Pi.single i 1
  let w (i : I) := f (basis i)
  have rep (x : I→ℝ) : price w x=f x := by
    have eq : x=∑ i,x i • basis i := by
      funext j
      simp [basis,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    calc price w x = ∑ i, f (x i • basis i) := by
           simp only [price,map_smul,smul_eq_mul,w,mul_comm]
         _ = f x := by rw [←map_sum,←eq]
  have self : z∈Iic z := fun i => le_rfl
  refine ⟨w,?_,fun x hx => by rw [rep,rep]; exact (lo z self).trans (gap.trans (hi x hx))⟩
  intro i
  by_contra h
  have neg : w i<0 := lt_of_not_ge h
  let r := (|u|+|f z|+1)/(-w i)
  have pos : 0≤r := div_nonneg (by linarith [abs_nonneg u,abs_nonneg (f z)]) (neg_nonneg.mpr neg.le)
  have lb : z-r • basis i∈Iic z := by
    intro j
    have e : 0≤basis i j := by
      by_cases eq : j=i
      · subst j; simp [basis]
      · simp [basis,Pi.single_eq_of_ne eq]
    change z j-r*basis i j≤z j
    linarith [mul_nonneg pos e]
  have le := lo _ lb
  rw [map_sub,map_smul] at le
  change f z-r*w i<u at le
  have cancel : r*(-w i)=|u|+|f z|+1 := div_mul_cancel₀ _ (neg_ne_zero.mpr neg.ne)
  linarith only [cancel,le,le_abs_self u,neg_abs_le (f z)]

/-- A finite adaptive experiment has a jointly feasible history-dependent
randomized policy precisely when every nonnegative scalar decision problem
admits the proposed vector of budgets. -/
theorem finite_policy_duality [Nonempty X] [Nonempty F] (E : Experiment I Q Y X F)
    (k : ℕ) (z : I→ℝ) :
    (∃ P : Policy Q Y X F k, charge E P ≤z) ↔
      ∀ w : I→ℝ, (∀ i,0≤w i) → bellman E k w ≤ price w z := by
  constructor
  · rintro ⟨P,hp⟩ w hw
    exact (bellman_lower E k w P).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (hw i))
  · intro all
    by_contra! bad
    have impossible : ∀ x∈attainable E k,¬x≤z := by rintro x ⟨P,rfl⟩; exact bad P
    obtain ⟨w,hw,h⟩ := price_separation (attainable_convex E k) (attainable_compact E k) z impossible
    obtain ⟨P,_,opt⟩ := bellman_attained E k w
    have lt := h (charge E P) ⟨P,rfl⟩
    rw [opt] at lt
    exact (not_lt_of_ge (all w hw)) lt

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
