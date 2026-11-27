import MatrixGames.EquilibriumCertificates.RareSuccessPacking

/-! # Separated interior saddles in a finite box of payoff matrices -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents.Interior
open MeasureTheory Set Function Real
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def board (H : ℝ) (p₀ q₀ : I→ℝ) (i j : I) :=
  H*((if i=j then 1 else 0)-q₀ i-p₀ j)

theorem row_pay (H : ℝ) (p₀ q₀ : I→ℝ) {q : I→ℝ} (hq : IsStrategy q) (i : I) :
    rowPay (board H p₀ q₀) q i = H*(q i-q₀ i-∑ j,p₀ j*q j) := by
  unfold rowPay board
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  simp [ite_mul,←Finset.mul_sum,hq.2]

theorem col_pay (H : ℝ) (p₀ q₀ : I→ℝ) {p : I→ℝ} (hp : IsStrategy p) (j : I) :
    colPay (board H p₀ q₀) p j = H*(p j-p₀ j-∑ i,q₀ i*p i) := by
  unfold colPay board
  calc
    _ = ∑ i, H*(((if j=i then 1 else 0)-p₀ j-q₀ i)*p i) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i=j
      · subst i; simp only [if_pos rfl]; ring
      · simp only [if_neg h,if_neg (Ne.symm h)]; ring
    _ = _ := by
      rw [←Finset.mul_sum]
      simp_rw [sub_mul,Finset.sum_sub_distrib]
      simp [ite_mul,←Finset.mul_sum,hp.2]

omit [DecidableEq I] in
private theorem mean (w : I→ℝ) (hw : IsStrategy w) (Y : I→ℝ) (v E K : ℝ)
    (vals : ∑ i,w i*Y i=v) (rich : ∀ i, 1≤K*w i) (kp : 0≤K)
    (ub : ∀ i,Y i≤v+E) (i j : I) : Y i-Y j ≤ K*E := by
  have tot : (∑ b, w b*(v+E-Y b)) = E := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hw.2,one_mul,vals]; ring
  have one := Finset.single_le_sum (fun (b:I) _ => mul_nonneg (hw.1 b) (sub_nonneg.mpr (ub b))) (Finset.mem_univ j)
  rw [tot] at one
  nlinarith only [ub i,mul_le_mul_of_nonneg_left one kp,
    mul_le_mul_of_nonneg_right (rich j) (sub_nonneg.mpr (ub j))]

private theorem centered {s : ℕ} [NeZero s] (x : Fin s→ℝ) {q : ℝ} (zero : ∑ j,x j=0)
    (diff : ∀ i j,x i-x j≤q) (i : Fin s) : |x i|≤q := by
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => diff i j)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => diff j i)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,zero,sub_zero,zero_sub] at a b
  have sp : 0<(s:ℝ) := by exact_mod_cast NeZero.pos s
  rw [abs_le]
  refine ⟨(mul_le_mul_iff_of_pos_left sp).mp (by linarith only [b,mul_neg (s:ℝ) q]),
    (mul_le_mul_iff_of_pos_left sp).mp a⟩

/-- Every approximate saddle lies in a coordinate box around the encoded
fully mixed pair. The curvature H scales the separation in both coordinates. -/
theorem location {s : ℕ} [NeZero s] {H ε K : ℝ} {a b p q : Fin s→ℝ}
    (ha : IsStrategy a) (hb : IsStrategy b) (kp : 0≤K) (arich : ∀ i, 1≤K*a i)
    (brich : ∀ j,1≤K*b j) (good : Good (board H a b) ε p q) :
    (∀ i, |H*(q i-b i)|≤K*(2*ε)) ∧ (∀ i, |H*(p i-a i)|≤K*(2*ε)) := by
  let A := board H a b
  let v := -H*(∑ i, a i*b i)
  have eqr i : rowPay A b i=v := by rw [row_pay _ _ _ hb]; dsimp [v]; ring
  have eqc j : colPay A a j=v := by
    rw [col_pay _ _ _ ha]; dsimp [v]; simp [mul_comm]
  have avgr : (∑ i,a i*rowPay A q i)=v := by
    rw [expectedPay_comm]; simp only [eqc,←Finset.mul_sum,good.2.1.2,mul_one]
  have avgc : (∑ j,b j*colPay A p j)=v := by
    simp_rw [mul_comm (b _) (colPay A p _)]
    rw [←expectedPay_comm]; simp only [eqr,←Finset.sum_mul,good.1.2,one_mul]
  have rbelow : v≤baseline A p q+ε := by
    rw [←avgr]
    calc
      _ ≤ ∑ i,a i*(baseline A p q+ε) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [good.2.2.1 i]) (ha.1 i)
      _ = _ := by rw [←Finset.sum_mul,ha.2,one_mul]
  have cabove : baseline A p q-ε≤v := by
    rw [←avgc]
    calc
      _ = ∑ j,b j*(baseline A p q-ε) := by rw [←Finset.sum_mul,hb.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [good.2.2.2 j]) (hb.1 j)
  have rr i j := mean a ha (rowPay A q) v (2*ε) K avgr arich kp
    (fun i => by linarith [good.2.2.1 i]) i j
  have cc i j := mean b hb (fun j => -colPay A p j) (-v) (2*ε) K
    (by simp only [mul_neg,Finset.sum_neg_distrib,avgc]) brich kp
    (fun j => by change -colPay A p j ≤ -v+2*ε; linarith [good.2.2.2 j]) i j
  constructor
  · apply centered
    · simp only [←Finset.mul_sum,Finset.sum_sub_distrib,good.2.1.2,hb.2,sub_self,mul_zero]
    · intro i j; have h := rr i j
      rw [row_pay _ _ _ good.2.1,row_pay _ _ _ good.2.1] at h
      linarith
  · apply centered
    · simp only [←Finset.mul_sum,Finset.sum_sub_distrib,good.1.2,ha.2,sub_self,mul_zero]
    · intro i j; have h := cc j i
      rw [col_pay _ _ _ good.1,col_pay _ _ _ good.1] at h
      linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents.Interior

