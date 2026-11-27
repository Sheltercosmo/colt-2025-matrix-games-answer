import MatrixGames.EquilibriumCertificates.AdditivePayoffCertificate
import MatrixGames.EquilibriumCertificates.GatedSampling

/-! # The worst instance-specific cost at high confidence

Two different matrices force the two summands. A replicated diagonal of large
amplitude forces full support on the shorter side, and hence exposure to every
cell. The zero matrix forces the statistical cost on both sides. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}

def worstPointwise (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨆ A : Fin n → Fin m → ℝ, pointwise A c ε δ

theorem pointwise_le_worst (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) :
    pointwise A c ε δ ≤ worstPointwise n m c ε δ := le_iSup (fun B => pointwise B c ε δ) A

def rectangularBenchmark (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  (n*m:ℕ)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)

variable [NeZero n] [NeZero m]

def groupOf (j : Fin m) : Fin n := if h : j.val<n then ⟨j,h⟩ else 0

omit [NeZero m] in
theorem group_surjective (h : n≤m) : Function.Surjective (groupOf (n:=n) (m:=m)) :=
  fun i => ⟨Fin.castLE h i,by simp [groupOf,i.isLt]⟩

/-- Columns beyond the first n duplicate the first column. -/
def replicatedDiagonal (n m : ℕ) [NeZero n] (ε : ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  if i=groupOf j then 4*(n:ℝ)*ε else 0

omit [NeZero m] in
theorem replicated_full_support (h : n≤m) {ε : ℝ} (he : 0<ε)
    (x : StrictAnswer (replicatedDiagonal n m ε) ε) : support x.p = Finset.univ := by
  classical
  ext i
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  by_contra! hn
  have pzero := le_antisymm hn (x.rowStrategy.1 i)
  obtain ⟨j,hj⟩ := group_surjective h i
  have cp : colPay (replicatedDiagonal n m ε) x.p j = 0 := by
    simp [colPay,replicatedDiagonal,mul_ite,hj,pzero]
  let v := baseline (replicatedDiagonal n m ε) x.p x.q
  have good := strict_good x he.le
  have vsmall : v≤ε := by
    have hh := good.2.2.2 j
    simpa [v,cp] using hh
  have bound (i : Fin n) : rowPay (replicatedDiagonal n m ε) x.q i ≤ 2*ε := by
    have hh := good.2.2.1 i
    change _ - v ≤ ε at hh
    linarith
  have sum : (∑ i, rowPay (replicatedDiagonal n m ε) x.q i) = 4*(n:ℝ)*ε := by
    unfold rowPay
    rw [Finset.sum_comm]
    simp [replicatedDiagonal,ite_mul,←Finset.mul_sum,x.colStrategy.2]
  have sb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  rw [sum] at sb
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sb
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  nlinarith [mul_pos np he]

variable [Nontrivial (Fin n)] [Nontrivial (Fin m)]

private theorem replicated_coverage (h : n≤m) {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c)
    (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    (n*m:ℕ) ≤ ENNReal.ofReal extractionConstant * pointwise (replicatedDiagonal n m ε) c ε δ := by
  refine le_trans ?_ (pointwise_envelope_lower (replicatedDiagonal n m ε) hc he hd small)
  apply le_iInf
  intro x
  have eq : footprint x=n*m := by simp [footprint,replicated_full_support h he x,cellCount,Nat.mul_comm]
  rw [eq]
  exact le_self_add

theorem worst_coverage {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c)
    (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    (n*m:ℕ) ≤ ENNReal.ofReal extractionConstant * worstPointwise n m c ε δ := by
  rcases le_total n m with h|h
  · exact (replicated_coverage h hc he hd small).trans (mul_le_mul_left' (pointwise_le_worst _ c ε δ) _)
  · let B := replicatedDiagonal m n ε
    have r := replicated_coverage h hc he hd small
    rw [Nat.mul_comm m n,←pointwise_dual B c ε δ] at r
    exact r.trans (mul_le_mul_left' (pointwise_le_worst _ c ε δ) _)

/-- On the flat matrix all nontrivial pure deviations have exactly the input
tolerance as slack. Uniformly in both dimensions its statistical cost has
order (n+m)c log(1/δ)/ε². -/
theorem flat_statistical_cost {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c)
    (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2) ≤
      8*ENNReal.ofReal extractionConstant * pointwise (fun (_ : Fin n) (_ : Fin m) => 0) c ε δ := by
  let u := fun _ : Fin n => (0:ℝ)
  let v := fun _ : Fin m => (0:ℝ)
  have A := (additive_pointwise_bounds u v 0 0 (fun _ => le_rfl) (fun _ => le_rfl) he hd hc small).1
  let G := additiveGapSum u v 0 0 ε
  have nn : 2≤n := Fin.nontrivial_iff_two_le.mp inferInstance
  have mm : 2≤m := Fin.nontrivial_iff_two_le.mp inferInstance
  have val : G = ((n:ℝ)+m-2)/ε^2 := by
    simp only [G,additiveGapSum,u,v,add_zero,sub_zero,Finset.sum_const,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 1≤m)]
    ring
  have stat : (c:ℝ)*((n:ℝ)+m)/ε^2 ≤ 2*((c:ℝ)*G) := by
    rw [val,←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right (sq_pos_of_pos he)]
    have nr : 2≤(n:ℝ) := by exact_mod_cast nn
    have mr : 2≤(m:ℝ) := by exact_mod_cast mm
    have d : (n:ℝ)+m ≤ 2*((n:ℝ)+m-2) := by linarith
    exact (mul_le_mul_of_nonneg_left d (show 0≤(c:ℝ) from c.2)).trans_eq (by ring)
  let L := ENNReal.ofReal (log (1/δ))
  have V := ENNReal.ofReal_le_ofReal stat
  rw [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat] at V
  have z : additivePayoff u v = (fun (_ : Fin n) (_ : Fin m) => (0:ℝ)) := by funext i j; simp [u,v,additivePayoff]
  rw [z] at A
  change _ + L*ENNReal.ofReal ((c:ℝ)*G) ≤ _ at A
  refine (mul_le_mul_left' V L).trans ?_
  rw [mul_left_comm L 2]
  have B := mul_le_mul_left' (le_add_self.trans A) (2:ℝ≥0∞)
  refine B.trans_eq ?_
  rw [←mul_assoc,←mul_assoc]
  norm_num

/-- Universal two-sided bounds for the worst instance-specific optimum and
the resulting lower bound for any single minimax algorithm. -/
theorem worst_pointwise_and_minimax {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c)
    (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    rectangularBenchmark n m c ε δ ≤ (9*ENNReal.ofReal extractionConstant)*worstPointwise n m c ε δ ∧
    worstPointwise n m c ε δ ≤ 27648*rectangularBenchmark n m c ε δ ∧
    rectangularBenchmark n m c ε δ ≤ (9*ENNReal.ofReal extractionConstant)*minimax n m c ε δ := by
  let W := worstPointwise n m c ε δ
  let K : ℝ≥0∞ := (n*m:ℕ)
  let b := ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)
  let C := ENNReal.ofReal extractionConstant
  have bound : b ≤ 8*C*W := (flat_statistical_cost (n:=n) (m:=m) hc he hd small).trans
    (mul_le_mul_left' (pointwise_le_worst _ c ε δ) _)
  have lower : rectangularBenchmark n m c ε δ ≤ (9*C)*W := by
    refine (add_le_add (worst_coverage (n:=n) (m:=m) hc he hd small) bound).trans_eq ?_
    change C*W+8*C*W=9*C*W
    ring
  refine ⟨lower,?_,?_⟩
  · apply iSup_le
    intro A
    refine (rectangular_pointwise_upper A he hc hd small).trans ?_
    change 24*K + 27648*ENNReal.ofReal (log (1/δ))*_ ≤ 27648*(K+b)
    rw [mul_add (27648:ℝ≥0∞) K b,mul_assoc]
    exact add_le_add_right (mul_le_mul_right' (by norm_num : (24:ℝ≥0∞)≤27648) K) _
  · exact lower.trans (mul_le_mul_left' (iSup_le (fun A => pointwise_le_minimax A c ε δ)) _)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
