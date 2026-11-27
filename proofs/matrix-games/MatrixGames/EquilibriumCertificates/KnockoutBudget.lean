import MatrixGames.EquilibriumCertificates.KnockoutSelection
import MatrixGames.EquilibriumCertificates.MixedActionMeasurements

/-! # Dimension-free confidence allocation for knockout validation -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
open MeasureTheory Real Set Augmentation
open scoped ENNReal NNReal BigOperators
noncomputable section

def radius (ε : ℝ) (h : ℕ) := ε/512*(7/8:ℝ)^h
def allocationSize (ε c L : ℝ) (h : ℕ) := 4194304*c*L/ε^2*(7/4:ℝ)^h
def contestants (H h : ℕ) := 2^(H-h)
def rounds (n : ℕ) := Nat.clog 2 n

private theorem geometric_sum {r : ℝ} (hr : 0≤r) (r1 : r<1) (H : ℕ) :
    ∑ h∈Finset.range H,r^h ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr r1)).mpr
  linarith only [geom_sum_mul_neg r H,pow_nonneg hr H]

/-- Following the true maximizer to the last match loses no more ε/32. -/
theorem cumulative_radius {ε : ℝ} (he : 0≤ε) (H : ℕ) :
    ∑ h∈Finset.range H,2*radius ε h ≤ ε/32 := by
  have pg := geometric_sum (by norm_num : 0≤(7/8:ℝ)) (by norm_num) H
  calc
    _ = (2*ε/512)*(∑ h∈Finset.range H,(7/8:ℝ)^h) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; unfold radius; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left pg he]

/-- The per-estimate tail decays geometrically with the round. -/
theorem round_error {ε c L : ℝ} (he : 0<ε) (hc : 0<c) (hL : 1≤L) (h : ℕ) :
    2*exp (-(radius ε h)^2*allocationSize ε c L h/(2*c)) ≤ exp (-L)/8*(1/2:ℝ)^h := by
  have eq : (radius ε h)^2*allocationSize ε c L h/(2*c) = 8*L*(343/256:ℝ)^h := by
    dsimp [radius,allocationSize]
    have powers : (((7/8:ℝ)^h)^2)*(7/4:ℝ)^h=(343/256:ℝ)^h := by
      rw [←pow_mul,mul_comm h 2,pow_mul,←mul_pow,show (7/8:ℝ)^2*(7/4)=343/256 by norm_num]
    rw [←powers]
    field_simp; ring
  have step : 1+(h:ℝ)*(87/256) ≤ (343/256:ℝ)^h := by
    simpa only [show 1+(87/256:ℝ)=343/256 by norm_num,mul_comm] using
      one_add_mul_le_pow (show (-2:ℝ)≤87/256 by norm_num) h
  have lo : L+(h:ℝ)+4≤ 8*L*(343/256:ℝ)^h := by
    nlinarith only [step,hL,mul_le_mul_of_nonneg_left step (show 0≤L by linarith),
      mul_le_mul_of_nonneg_right hL ((Nat.cast_nonneg h : (0:ℝ)≤h)),(Nat.cast_nonneg h : (0:ℝ)≤h)]
  have hneg : exp (-1) ≤ 1/2 := by
    rw [exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  have four : exp (-4)≤1/16 := by
    have := pow_le_pow_left₀ (exp_pos _).le hneg 4
    rw [←exp_nat_mul] at this; norm_num at this; exact this
  have e := exp_le_exp.mpr (neg_le_neg lo)
  rw [show -(radius ε h)^2*allocationSize ε c L h/(2*c) = -((radius ε h)^2*allocationSize ε c L h/(2*c)) by ring,eq]
  have de : exp (-(L+(h:ℝ)+4))=exp (-L)*exp (-1)^h*exp (-4) := by
    rw [←exp_nat_mul,←exp_add,←exp_add]; congr 1; ring
  rw [de] at e
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hneg h) (exp_pos (-L)).le
  nlinarith only [e,mul_le_mul hh four (exp_pos _).le (by positivity)]

theorem allocation_positive {ε c L : ℝ} (he : 0<ε) (hc : 0<c) (hL : 0<L) (h : ℕ) :
    0<allocationSize ε c L h := by unfold allocationSize; positivity

/-- Summing the risks of two ancestors per round charges at most half the
input confidence budget exp(-L), independent of tournament size. -/
theorem tournament_error {ε c L : ℝ} (he : 0<ε) (hc : 0<c) (hL : 1≤L) (H : ℕ) :
    (∑ h : Fin H,2*(2*exp (-(radius ε h)^2*allocationSize ε c L h/(2*c)))) ≤ exp (-L)/2 := by
  have one := Finset.sum_le_sum (s:=Finset.univ) (fun h _ => mul_le_mul_of_nonneg_left (round_error he hc hL (h : Fin H)) (by norm_num : (0:ℝ)≤2))
  refine one.trans ?_
  have f : (∑ h : Fin H, 2*(exp (-L)/8*(1/2:ℝ)^h.val)) =
      (exp (-L)/4)*∑ h∈Finset.range H,(1/2:ℝ)^h := by
    rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_; ring
  rw [f]
  have pg := geometric_sum (by norm_num : 0≤(1/2:ℝ)) (by norm_num) H
  nlinarith only [mul_le_mul_of_nonneg_left pg (exp_pos (-L)).le]

/-- Total assay time on all contestants, plus a fresh final measurement. -/
def queryBudget (H m : ℕ) (ε c L : ℝ) :=
  ∑ h∈Finset.range (H+1), contestants H h*capacity (allocationSize ε c L h) m

theorem query_budget {ε c L : ℝ} (he : 0<ε) (hc : 0<c) (hL : 0<L) (H m : ℕ) :
    (queryBudget H m ε c L:ℝ) ≤ (2:ℝ)^H*(2*((m:ℝ)+1)+33554432*c*L/ε^2) := by
  let C := 4194304*c*L/ε^2
  have cp : 0≤C := by dsimp [C]; positivity
  have unit (h : ℕ) (hh : h∈Finset.range (H+1)) : (contestants H h : ℝ)*capacity (allocationSize ε c L h) m ≤
      (2:ℝ)^H*(((m:ℝ)+1)*(1/2:ℝ)^h+C*(7/8:ℝ)^h) := by
    have lh : h≤H := by have := Finset.mem_range.mp hh; omega
    have id : (contestants H h:ℝ)=(2:ℝ)^H/(2:ℝ)^h := by
      unfold contestants; push_cast; exact pow_sub₀ _ (by norm_num) lh
    have cc := (Nat.ceil_lt_add_one (allocation_positive he hc hL h).le).le
    have hb : (capacity (allocationSize ε c L h) m:ℝ) ≤ (m:ℝ)+1+C*(7/4:ℝ)^h := by
      unfold capacity; push_cast; dsimp [allocationSize,C] at cc ⊢; linarith
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
    have small : (7/8:ℝ)^h = (7/4:ℝ)^h/(2:ℝ)^h := by rw [←div_pow]; norm_num
    rw [id,small,div_pow (1:ℝ) 2,one_pow]; ring
  have h := Finset.sum_le_sum unit
  unfold queryBudget; push_cast
  refine h.trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have u := geometric_sum (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (H+1)
  have v := geometric_sum (by norm_num : 0≤(7/8:ℝ)) (by norm_num) (H+1)
  have B := add_le_add (mul_le_mul_of_nonneg_left u (show (0:ℝ)≤m+1 by positivity))
    (mul_le_mul_of_nonneg_left v cp)
  refine B.trans_eq ?_
  dsimp [C]; ring

theorem padded_tree_size {n : ℕ} (hn : 1<n) : n ≤ 2^rounds n ∧ 2^rounds n ≤ 2*n := by
  have lo := Nat.le_pow_clog (by norm_num : 1<2) n
  have hi := Nat.pow_pred_clog_lt_self (by norm_num : 1<2) hn
  change n≤2^Nat.clog 2 n ∧ 2^Nat.clog 2 n ≤ _
  refine ⟨lo,?_⟩
  have nz : Nat.clog 2 n≠0 := fun e => by rw [e,pow_zero] at lo; omega
  change 2^(Nat.clog 2 n-1)<n at hi
  calc
    _ = 2^(Nat.clog 2 n-1+1) := by congr 1; omega
    _ = _ := pow_succ _ _
    _ ≤ _ := by omega

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout

