import MatrixGames.EquilibriumCertificates.LabeledHiddenRows

/-! # Recovering the hidden label from any valid recommendation -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch.Labeled
open Real Set Function
open scoped BigOperators
noncomputable section
variable {r m k J : ℕ}

private theorem sum_other (s : Fin r) (p : Fin (r+1)→ℝ) :
    (∑ i : Fin r, if i=s then 0 else p i.succ) = (∑ i : Fin r,p i.succ)-p s.succ := by
  simp [Finset.sum_ite,Finset.filter_ne',Finset.sum_erase_eq_sub]

private def marked (M : Marks r k) (s : Fin r) (p : Fin (r+1)→ℝ) (j : Fin k) :=
  ∑ i, if i≠s ∧ M i=j then p i.succ else 0

private theorem sum_marked (M : Marks r k) (s : Fin r) (p : Fin (r+1)→ℝ) :
    (∑ j, marked M s p j) = (∑ i : Fin r, p i.succ)-p s.succ := by
  unfold marked
  rw [Finset.sum_comm]
  simp_rw [show ∀ i : Fin r, (∑ j : Fin k, if i≠s ∧ M i=j then p i.succ else 0) =
    (if i=s then 0 else p i.succ) by intro i; by_cases h : i=s <;> simp [h]]
  exact sum_other s p

private theorem plus_bound (C : PairColumns m k) (M : Marks r k) (s : Fin r) {t g w B H : ℝ}
    (ht : 0<t) (hg : 0≤g) (wg : w≤g) (large : 2*g≤t*B) (p : Fin (r+1)→ℝ) (hp : IsStrategy p)
    (v : Fin m) (j : Fin k) (hv : C.code v=some (j,false)) :
    colPay (board C M (some s) g w B H t) p v.succ ≤
      -g*p 0+B*(∑ i : Fin r,p i.succ)-(H+B)*marked M s p j := by
  have cap : (w+g)/t-g ≤ B := by
    have h : (w+g)/t ≤ B := (div_le_iff₀ ht).mpr (by linarith [mul_comm t B])
    linarith
  unfold colPay marked
  rw [Fin.sum_univ_succ,Finset.mul_sum,Finset.mul_sum,add_sub_assoc,←Finset.sum_sub_distrib]
  simp only [board,Fin.cases_zero,Fin.cases_succ,hv,baseRow]
  apply add_le_add (by rw [mul_comm])
  apply Finset.sum_le_sum
  intro i _
  by_cases e : i=s
  · subst i; by_cases d : M s=j <;> simp [ordinaryPay,d] <;>
      nlinarith [mul_le_mul_of_nonneg_left cap (hp.1 s.succ)]
  · by_cases d : M i=j <;> simp [ordinaryPay,e,d] <;> ring_nf <;> rfl

private theorem special_bound (C : PairColumns m k) (M : Marks r k) (s : Fin r) {t g w B H : ℝ}
    (hH : 0≤H+B) (p : Fin (r+1)→ℝ) (hp : IsStrategy p)
    (v : Fin m) (b : Bool) (hv : C.code v=some (M s,b)) :
    colPay (board C M (some s) g w B H t) p v.succ ≤
      p 0*baseRow g (some (M s,b)) + p s.succ * (if b then (w-g)/t+g else (w+g)/t-g)
      + B*((∑ i : Fin r, p i.succ)-p s.succ) := by
  unfold colPay
  rw [Fin.sum_univ_succ]
  simp only [board,Fin.cases_zero,Fin.cases_succ,hv]
  rw [add_assoc]
  apply add_le_add_left
  rw [←sum_other,Finset.mul_sum]
  let v₀ := if b then (w-g)/t+g else (w+g)/t-g
  have pure : p s.succ*v₀ = ∑ i : Fin r, (if i=s then p i.succ*v₀ else 0) := by simp
  change _ ≤ p s.succ*v₀ + _
  rw [pure,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : i=s
  · subst i; simp [ordinaryPay,v₀]
  · by_cases d : M i=M s <;> cases b <;> simp [ordinaryPay,e,d,mul_comm]
    nlinarith [mul_nonneg hH (hp.1 i.succ)]


set_option maxHeartbeats 800000 in
/-- The true label is determined to a relative error of order w/g by the
reported weight on the secret row. No assumption about the returned support
is required. -/
theorem weight_interval (C : PairColumns m k) (M : Marks r k) (s : Fin r) {ε t g w B H : ℝ}
    (he : 0<ε) (ht : 0<t) (ht1 : t≤1) (hw : 0<w) (wg : 8*w≤g) (ew : 3*ε≤w)
    (tw : t*w≤ε) (large : 2*g≤t*B) (hB : 0≤B) (hH : k*(B+g)^2 ≤ H*w) (nonnegH : 0≤H)
    {p : Fin (r+1)→ℝ} {q : Fin (m+1)→ℝ} (good : Good (board C M (some s) g w B H t) ε p q) :
    -(5*w*t) ≤ g*(p s.succ-t) ∧ g*(p s.succ-t) ≤ 5*w*t := by
  let x := ∑ i : Fin r,p i.succ
  let z := p s.succ
  let y := x-z
  have hx : p 0+x=1 := (Fin.sum_univ_succ p).symm.trans good.1.2
  have sx : x≤1 := by linarith [good.1.1 0]
  have zp : 0≤z := good.1.1 _
  have yp : 0≤y := sub_nonneg.mpr (Finset.single_le_sum (fun (i:Fin r) _ => good.1.1 i.succ) (Finset.mem_univ s))
  have gp : 0<g := by linarith
  have wg' : w≤g := by linarith
  let A := board C M (some s) g w B H t
  have safe : ∀ j, -t*w≤colPay A (mixture s t) j := Fin.cases
    (by rw [show colPay A (mixture s t) 0 = _ from mixture_column C M s t g w B H 0]; simp [board,A])
    (fun v => (by nlinarith [mul_pos ht hw] : -t*w≤w).trans (ordinary_security C M s ht ht1 hw.le wg' large v))
  have guaranteed (v : Fin m) : -3*ε ≤ colPay A p v.succ :=
    (by linarith : -3*ε≤ -t*w-2*ε).trans (guaranteed_column good (mixture_strategy s ht.le ht1) safe v.succ)
  have localBound (j : Fin k) : (H+B)*marked M s p j ≤ B+g := by
    obtain ⟨v,hv⟩ := C.read j false
    have ub := (guaranteed v).trans (plus_bound C M s ht gp.le wg' large p good.1 v j hv)
    change _ ≤ -g*p 0+B*x-_ at ub
    nlinarith [mul_le_mul_of_nonneg_left sx hB,mul_nonneg gp.le (good.1.1 0)]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => localBound j)
  rw [←Finset.mul_sum,sum_marked] at total
  change (H+B)*y ≤ _ at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have sparse : (B+g)*y ≤ w := by
    apply (mul_le_mul_iff_of_pos_left (show 0<B+g by linarith)).mp
    have q₁ := mul_le_mul_of_nonneg_right hH yp
    have q₂ := mul_le_mul_of_nonneg_right total hw.le
    by_cases hk : k=0
    · subst k; exact Fin.elim0 (M s)
    have kp : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    apply (mul_le_mul_iff_of_pos_left kp).mp
    nlinarith [mul_nonneg (mul_nonneg hB yp) hw.le]
  have bound (b : Bool) : -3*ε ≤ p 0*baseRow g (some (M s,b)) +
      z*(if b then (w-g)/t+g else (w+g)/t-g)+B*y := by
    obtain ⟨v,hv⟩ := C.read (M s) b
    exact (guaranteed v).trans (special_bound C M s (add_nonneg nonnegH hB) p good.1 v b hv)
  have a := bound false
  have b := bound true
  change -3*ε ≤ p 0*(-g) + z*((w+g)/t-g)+B*y at a
  change -3*ε ≤ p 0*g + z*((w-g)/t+g)+B*y at b
  have rep : p 0=1-z-y := by dsimp [y,z]; linarith
  rw [rep] at a b
  have ua : -3*ε ≤ -g+z*((w+g)/t)+w := by nlinarith
  have ub : -3*ε ≤ g+z*((w-g)/t)+w := by nlinarith [mul_nonneg gp.le yp]
  have clean₁ := mul_le_mul_of_nonneg_right ua ht.le
  have clean₂ := mul_le_mul_of_nonneg_right ub ht.le
  field_simp at clean₁ clean₂
  have zz : z ≤ 2*t := by
    by_contra! too
    have pg : 0<g-w := by linarith
    have cond : 0 ≤ (g-4*w)*t := mul_nonneg (by linarith) ht.le
    nlinarith [mul_lt_mul_of_pos_left too pg,mul_le_mul_of_nonneg_right ew ht.le]
  have small := mul_le_mul_of_nonneg_left zz hw.le
  change -(5*w*t) ≤ g*(z-t) ∧ _
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right ew ht.le]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch.Labeled

