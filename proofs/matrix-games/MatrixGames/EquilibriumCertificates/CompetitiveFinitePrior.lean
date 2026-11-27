import MatrixGames.EquilibriumCertificates.FinitePriorDuality

/-! # Exact competitive thresholds on a finite set of noisy environments -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Finset
open scoped BigOperators
noncomputable section
variable {I Q Y X F O : Type*} [Fintype I] [Fintype Q] [Fintype Y] [Fintype X] [Fintype F] [Nonempty O]

def rescaleExperiment (E : Experiment I Q Y X F) (g : I→ℝ) : Experiment I Q Y X F :=
  { E with queryCharge := fun i q => g i*E.queryCharge i q
           reportCharge := fun i x => g i*E.reportCharge i x
           finalCharge := fun i z => g i*E.finalCharge i z }

omit [Fintype I] in
theorem rescale_charge (E : Experiment I Q Y X F) (g : I→ℝ) (k : ℕ) (P : Policy Q Y X F k) (i : I) :
    charge (rescaleExperiment E g) P i=g i*charge E P i := by
  induction k with
  | zero =>
    cases P with | final μ =>
      simp only [charge,rescaleExperiment,mul_sum]
      apply sum_congr rfl; intro z _; ring
  | succ k ih =>
    cases P with | step μ next =>
      simp only [charge,mul_sum]
      apply sum_congr rfl; intro z _
      cases z with
      | inl x => dsimp [rescaleExperiment]; ring
      | inr q =>
        dsimp only
        simp only [ih]
        simp only [rescaleExperiment,mul_add,mul_sum]
        simp only [mul_comm,mul_left_comm,mul_assoc]

theorem rescale_bellman [Nonempty X] [Nonempty F] (E : Experiment I Q Y X F)
    (g w : I→ℝ) (k : ℕ) :
    bellman (rescaleExperiment E g) k w = bellman E k (fun i => w i*g i) := by
  have eq (P : Policy Q Y X F k) :
      price w (charge (rescaleExperiment E g) P) = price (fun i => w i*g i) (charge E P) := by
    simp only [price,rescale_charge,mul_assoc]
  obtain ⟨P,_,a⟩ := bellman_attained E k (fun i => w i*g i)
  obtain ⟨R,_,b⟩ := bellman_attained (rescaleExperiment E g) k w
  exact le_antisymm ((bellman_lower _ k w P).trans_eq ((eq P).trans a))
    ((bellman_lower E k (fun i => w i*g i) R).trans_eq ((eq R).symm.trans b))

private def waitPlan (good : I→O→Prop) (q : Q) [DecidableEq Q] [DecidableEq (Profile good)] :
    (k : ℕ) → Policy Q Y (Profile good) Unit k
  | 0 => .final (pureLottery ())
  | k+1 => .step (pureLottery (.inr q)) (fun _ _ => waitPlan good q k)

omit [Nonempty O] in
private theorem waitPlan_charge (obs : I→Q→Lottery Y) (good : I→O→Prop) (q : Q)
    [DecidableEq Q] [DecidableEq (Profile good)] (k : ℕ) (i : I) :
    charge (priorExperiment obs good) (waitPlan good q k) (.inl i)=k ∧
    charge (priorExperiment obs good) (waitPlan good q k) (.inr i)=0 := by
  classical
  induction k with
  | zero => simp [waitPlan,charge,priorExperiment]
  | succ k ih =>
    simp only [waitPlan,charge,pureLottery,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,ih]
    simp [priorExperiment,←sum_mul,(obs i q).total,add_comm]

/-- For a specified nonempty finite environment list, a single adaptive
policy meets both its normalized cost budget and all direct-error constraints
if and only if all two-price Bellman lower bounds pass. The cost multipliers
enter divided by their own named complexities. -/
theorem competitive_finite_prior [Nonempty Q] [Nonempty I] (obs : I→Q→Lottery Y) (good : I→O→Prop)
    (t : I→ℝ) (tp : ∀ i,0<t i) (k : ℕ) {r δ : ℝ} (hr : 0≤r) (hd : 0<δ) :
    (∃ P : Policy Q Y (Profile good) Unit k,
      (∀ i,charge (priorExperiment obs good) P (.inl i)≤r*t i) ∧
      ∀ i,charge (priorExperiment obs good) P (.inr i)≤δ) ↔
      ∀ (π e : I→ℝ), (∀ i,0≤π i) → (∑ i,π i)=1 → (∀ i,0≤e i) →
        (∑ i,e i)≤(univ.sup' univ_nonempty (fun i => (k:ℝ)/t i))/δ →
        priorValue obs good k (fun i => π i/t i) e ≤ r+δ*(∑ i,e i) := by
  classical
  let E := priorExperiment obs good
  let g : I⊕I→ℝ := Sum.elim (fun i => (t i)⁻¹) (fun _ => 1)
  let U := univ.sup' univ_nonempty (fun i => (k:ℝ)/t i)
  let q := Classical.choice (inferInstance : Nonempty Q)
  have same (P : Policy Q Y (Profile good) Unit k) :
      ((∀ i,charge (rescaleExperiment E g) P (.inl i)≤r) ∧ ∀ i,charge (rescaleExperiment E g) P (.inr i)≤δ) ↔
      ((∀ i,charge E P (.inl i)≤r*t i) ∧ ∀ i,charge E P (.inr i)≤δ) := by
    simp only [rescale_charge,g,Sum.elim_inl,Sum.elim_inr,one_mul,inv_mul_eq_div,div_le_iff₀ (tp _)]
  have fallback : ∃ P : Policy Q Y (Profile good) Unit k, (∀ i,charge (rescaleExperiment E g) P (.inl i)≤U) ∧
      ∀ i,charge (rescaleExperiment E g) P (.inr i)=0 := by
    refine ⟨waitPlan good q k,fun i => ?_,fun i => ?_⟩
    · rw [rescale_charge]
      change (t i)⁻¹*charge E _ (.inl i)≤U
      rw [(waitPlan_charge obs good q k i).1,inv_mul_eq_div]
      exact le_sup' (fun j : I => (k:ℝ)/t j) (mem_univ i)
    · rw [rescale_charge]; change 1*charge E _ (.inr i)=0
      rw [(waitPlan_charge obs good q k i).2,mul_zero]
  have eq (π e : I→ℝ) :
      bellman (rescaleExperiment E g) k (Sum.elim π e)=priorValue obs good k (fun i => π i/t i) e := by
    rw [rescale_bellman,priorValue]
    congr 1
    funext i
    cases i <;> simp [g,div_eq_mul_inv]
  have h := normalized_prior_duality (rescaleExperiment E g) k hr hd fallback
  simpa only [same,eq] using h

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
