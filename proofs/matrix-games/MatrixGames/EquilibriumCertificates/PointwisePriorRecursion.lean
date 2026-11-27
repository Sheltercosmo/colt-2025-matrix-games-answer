import MatrixGames.EquilibriumCertificates.FinitePriorDuality

/-! # A finite-prior pointwise experiment with mandatory overflow fallback -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Finset
open scoped BigOperators
noncomputable section
variable {T I Q Y O : Type*} [Fintype T] [Fintype I] [Fintype Q] [Fintype Y] [Nonempty O]

/-- The missing mass is exactly the distinguished overflow symbol. -/
def withoutOverflow (p : Lottery (Option Y)) : SubLottery Y where
  mass y := p.mass (some y)
  nonneg y := p.nonneg _
  total_le := by
    have h := p.total
    rw [Fintype.sum_option] at h
    linarith [p.nonneg none]

abbrev Stop (good : I→O→Prop) := Unit⊕Profile good

def stopCharge (good : I→O→Prop) (U : ℝ) : T⊕I→Stop good→ℝ
  | .inl _, .inl _ => U
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr i, .inr s => by classical exact if i∈s.val then 0 else 1

def boundedExperiment (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop) (U : ℝ) :
    Experiment (T⊕I) Q Y (Stop good) (Stop good) where
  observation i q := withoutOverflow (obs i q)
  queryCharge i q := i.elim (fun t => 1+U*(obs (.inl t) q).mass none) (fun _ => 0)
  reportCharge := stopCharge good U
  finalCharge := stopCharge good U

def stopPrice (good : I→O→Prop) (U : ℝ) (c : T→ℝ) (e : I→ℝ) :=
  min (U*(∑ t,c t)) ((∑ i,e i)-greatestReward good e)

def boundedPriorValue (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop) (U : ℝ)
    (k : ℕ) (c : T→ℝ) (e : I→ℝ) :=
  bellman (boundedExperiment obs good U) k (Sum.elim c e)

private theorem least_stop (good : I→O→Prop) (U : ℝ) (c : T→ℝ) (e : I→ℝ) :
    least (fun z : Stop good => price (Sum.elim c e) (fun i => stopCharge good U i z)) =
      stopPrice good U c e := by
  classical
  rw [least_sum,stopPrice]
  congr 1
  · simp [least,price,stopCharge,Fintype.sum_sum_type,mul_sum,sum_mul,mul_comm U]
  · rw [←least_report]
    congr 1
    funext s
    simp only [price,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,stopCharge,mul_zero,sum_const_zero,zero_add]
    unfold miss
    apply sum_congr rfl; intro i _; split <;> simp

theorem boundedPriorValue_zero (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop)
    (U : ℝ) (c : T→ℝ) (e : I→ℝ) :
    boundedPriorValue obs good U 0 c e=stopPrice good U c e := least_stop .. 

private theorem least_add {S : Type*} [Fintype S] [Nonempty S] (v : S→ℝ) (b : ℝ) :
    least (fun q => b+v q)=b+least v := by
  obtain ⟨q,_,hq⟩ := exists_mem_eq_inf' univ_nonempty v
  obtain ⟨r,_,hr⟩ := exists_mem_eq_inf' univ_nonempty (fun j => b+v j)
  apply le_antisymm
  · exact (inf'_le (fun j => b+v j) (mem_univ q)).trans_eq (congrArg (b+·) hq.symm)
  · exact (add_le_add_left (inf'_le v (mem_univ r)) b).trans_eq hr.symm

theorem boundedPriorValue_succ [Nonempty Q] (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop)
    (U : ℝ) (k : ℕ) (c : T→ℝ) (e : I→ℝ) :
    boundedPriorValue obs good U (k+1) c e =
      min (stopPrice good U c e)
        ((∑ t,c t)+least fun q => U*(∑ t,c t*(obs (.inl t) q).mass none)+
          ∑ y,boundedPriorValue obs good U k (fun t => c t*(obs (.inl t) q).mass (some y))
            (fun i => e i*(obs (.inr i) q).mass (some y))) := by
  unfold boundedPriorValue
  rw [bellman,least_sum]
  congr 1
  · exact least_stop ..
  · rw [←least_add]
    congr 1
    funext q
    rw [decisionValue,←add_assoc]
    congr 1
    · simp only [price,boundedExperiment,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,
        add_zero,mul_add,mul_one,sum_add_distrib,mul_sum]
      congr 1; apply sum_congr rfl; intro t _; ring
    · apply sum_congr rfl; intro y _
      congr 1
      funext i
      cases i <;> rfl

private def deferPlan (good : I→O→Prop) [DecidableEq (Stop good)] [DecidableEq Q] :
    (k : ℕ) → Policy Q Y (Stop good) (Stop good) k
  | 0 => .final (pureLottery (.inl ()))
  | k+1 => .step (pureLottery (.inl (.inl ()))) (fun _ _ => deferPlan good k)

theorem bounded_prior_duality (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop)
    (U : ℝ) (k : ℕ) {r δ : ℝ} (hr : 0≤r) (hd : 0<δ) :
    let E := boundedExperiment obs good U
    (∃ P : Policy Q Y (Stop good) (Stop good) k,
      (∀ t,charge E P (.inl t)≤r) ∧ ∀ i,charge E P (.inr i)≤δ) ↔
      ∀ (π : T→ℝ) (e : I→ℝ), (∀ t,0≤π t) → (∑ t,π t)=1 →
        (∀ i,0≤e i) → (∑ i,e i)≤U/δ → boundedPriorValue obs good U k π e ≤ r+δ*(∑ i,e i) := by
  classical
  apply normalized_prior_duality _ _ hr hd
  refine ⟨deferPlan good k,fun t => ?_,fun i => ?_⟩ <;> cases k <;>
    simp [deferPlan,charge,stopCharge,boundedExperiment,pureLottery,ite_mul]

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
