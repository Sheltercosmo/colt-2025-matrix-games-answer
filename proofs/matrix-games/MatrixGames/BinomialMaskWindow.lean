import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Counting almost equal row and column masks by complementing the second
mask. This puts their joint size in a window around the middle of 2n. -/
namespace GameUniqueness.BinomialWindow
open Finset Filter
open scoped Topology BigOperators

noncomputable def fraction (n : ℕ) : ℝ := (n.centralBinom:ℝ)/4^n

theorem central_bound (n : ℕ) : fraction n ^ 2 * (n+1:ℝ) ≤ 1 := by
  induction n with
  | zero => norm_num [fraction]
  | succ n ih =>
    have hh : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
        2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hf : fraction (n+1) = fraction n * ((2*(n:ℝ)+1)/(2*((n:ℝ)+1))) := by
      unfold fraction
      rw [pow_succ]
      field_simp
      linear_combination (2*(4:ℝ)^n)*hh
    have ratio : (2*(n:ℝ)+1)^2*((n:ℝ)+2)/(4*((n:ℝ)+1)^3) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [show (0:ℝ) ≤ n by positivity]
    rw [hf,Nat.cast_succ]
    calc
      _ = (fraction n^2*((n:ℝ)+1))*((2*(n:ℝ)+1)^2*((n:ℝ)+2)/(4*((n:ℝ)+1)^3)) := by
        field_simp; ring
      _ ≤ 1*1 := mul_le_mul ih ratio (by positivity) zero_le_one
      _ = 1 := one_mul _

theorem central_le (n : ℕ) : fraction n ≤ 1/Real.sqrt ((n:ℝ)+1) := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  have h := central_bound n
  nlinarith only [show (fraction n * Real.sqrt ((n:ℝ)+1))^2 ≤ 1 by
    rw [mul_pow,Real.sq_sqrt (by positivity)]; exact h,
    sq_nonneg (fraction n * Real.sqrt ((n:ℝ)+1)-1)]

def pairs (n K : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun p => max p.1.card p.2.card - min p.1.card p.2.card ≤ K

private theorem count_le (n : ℕ) (P : Finset (Fin n) × Finset (Fin n) → Prop) [DecidablePred P]
    (sizes : Finset ℕ) (hit : ∀ p, P p → p.1.card + (n-p.2.card) ∈ sizes) :
    (univ.filter P).card ≤ sizes.card*n.centralBinom := by
  classical
  let S (k : ℕ) := (univ : Finset (Fin n ⊕ Fin n)).powersetCard k
  let f (p : Finset (Fin n) × Finset (Fin n)) := p.1.disjSum p.2ᶜ
  have inj : Function.Injective f := by
    intro x y h
    have h' : (x.1,x.2ᶜ) = (y.1,y.2ᶜ) := Finset.sumEquiv.symm.injective h
    have h₁ := congrArg (fun p : Finset (Fin n) × Finset (Fin n) => p.1) h'
    have h₂ := congrArg (fun p : Finset (Fin n) × Finset (Fin n) => p.2) h'
    exact Prod.ext h₁ (compl_injective h₂)
  have inc (p) (hp : p ∈ univ.filter P) : f p ∈ sizes.biUnion S := by
    refine mem_biUnion.mpr ⟨(f p).card,?_,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    simpa only [f,card_disjSum,card_compl,Fintype.card_fin] using hit p (mem_filter.mp hp).2
  calc
    _ ≤ (sizes.biUnion S).card := card_le_card_of_injOn f inc inj.injOn
    _ ≤ ∑ k ∈ sizes, (S k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ sizes, n.centralBinom := by
      apply sum_le_sum
      intro k _
      simpa only [S,card_powersetCard,card_univ,Fintype.card_sum,Fintype.card_fin,←two_mul] using
        Nat.choose_le_centralBinom k n
    _ = _ := by simp

theorem pairs_le (n K : ℕ) : (pairs n K).card ≤ (2*K+1)*n.centralBinom := by
  apply (count_le n _ (Icc (n-K) (n+K)) ?_).trans
  · apply Nat.mul_le_mul_right
    rw [Nat.card_Icc]; omega
  · intro p hp
    change max p.1.card p.2.card - min p.1.card p.2.card ≤ K at hp
    have h₂ : p.2.card ≤ n := by simpa using card_le_univ p.2
    rw [mem_Icc]; omega

private theorem exact_count (n k : ℕ) :
    (univ.filter (fun p : Finset (Fin n) × Finset (Fin n) =>
      max p.1.card p.2.card - min p.1.card p.2.card = k)).card ≤ 2*n.centralBinom := by
  apply (count_le n _ {n-k,n+k} ?_).trans (Nat.mul_le_mul_right _ card_le_two)
  intro p hp
  have h₂ : p.2.card ≤ n := by simpa using card_le_univ p.2
  simp only [mem_insert,mem_singleton]
  omega

/-- A geometric weight on mask-size differences sums to a single central
binomial coefficient times a dimension-free constant. -/
theorem weighted_count (n : ℕ) (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q < 1) :
    (∑ I : Finset (Fin n), ∑ J : Finset (Fin n), q^(max I.card J.card-min I.card J.card)) ≤
      (2*n.centralBinom:ℝ)/(1-q) := by
  classical
  let gap (p : Finset (Fin n) × Finset (Fin n)) := max p.1.card p.2.card-min p.1.card p.2.card
  have mem (p) : gap p ∈ range (n+1) := by
    have h₁ : p.1.card ≤ n := by simpa using card_le_univ p.1
    have h₂ : p.2.card ≤ n := by simpa using card_le_univ p.2
    rw [mem_range]; dsimp [gap]; omega
  rw [←Fintype.sum_prod_type']
  change (∑ p, q^(gap p)) ≤ _
  calc
    _ = ∑ p, ∑ k ∈ range (n+1), if gap p = k then q^k else 0 := by simp [mem]
    _ = ∑ k ∈ range (n+1), ∑ p, if gap p = k then q^k else 0 := sum_comm
    _ ≤ ∑ k ∈ range (n+1), (2*n.centralBinom:ℝ)*q^k := by
      apply sum_le_sum
      intro k _
      rw [sum_ite]
      simp only [sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg h₀ _)
      exact_mod_cast exact_count n k
    _ ≤ _ := by
      rw [←mul_sum,div_eq_mul_inv,←tsum_geometric_of_lt_one h₀ h₁]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one h₀ h₁).sum_le_tsum _
        (fun k _ => pow_nonneg h₀ k)) (by positivity)

theorem near_count (n K : ℕ) :
    (∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
      if max I.card J.card - min I.card J.card ≤ K then (1:ℝ) else 0) = (pairs n K).card := by
  classical
  rw [←Fintype.sum_prod_type']
  simp [pairs,Finset.sum_ite]

theorem near_fraction_tendsto (K : ℕ) :
    Tendsto (fun n : ℕ => (∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
      if max I.card J.card-min I.card J.card ≤ K then (1:ℝ) else 0)/(4:ℝ)^n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hlim := (tendsto_const_nhds (x := (2*(K:ℝ)+1))).div_atTop ht
  apply squeeze_zero (fun n => by rw [near_count]; positivity) _ hlim
  intro n
  rw [near_count]
  have h : ((pairs n K).card:ℝ) ≤ (2*(K:ℝ)+1)*(n.centralBinom:ℝ) := by exact_mod_cast pairs_le n K
  calc
    _ ≤ (2*(K:ℝ)+1)*fraction n := by
      rw [fraction,mul_div_assoc']; exact div_le_div_of_nonneg_right h (by positivity)
    _ ≤ _ := by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (central_le n) (by positivity : 0≤2*(K:ℝ)+1)

end GameUniqueness.BinomialWindow
