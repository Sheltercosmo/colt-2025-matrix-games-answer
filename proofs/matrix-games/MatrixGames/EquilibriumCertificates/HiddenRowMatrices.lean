import MatrixGames.EquilibriumCertificates.HiddenRowDiscovery
import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem

/-! # Matrices with one hidden usable row

Row and column zero serve as anchors. Each ordinary row except the secret
has one large negative entry. Any approximate equilibrium puts more than
half its ordinary-row mass on the secret row. A named certificate uses the
anchor row, the secret row, and the anchor column.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {r k : ℕ}

def matrix (M : Marks r k) (s : Option (Fin r)) (g B H : ℝ) : Board (r+1) (k+1) :=
  Fin.cases (Fin.cases 0 (fun _ => -g)) (fun i => Fin.cases (-g)
    (fun j => if some i ≠ s ∧ M i = j then -H else B))

def ordinary : Fin r × Fin k ↪ Cell (r+1) (k+1) where
  toFun a := (a.1.succ,a.2.succ)
  inj' := by
    rintro ⟨i,j⟩ ⟨v,w⟩ h
    exact Prod.ext (Fin.succ_injective r (show i.succ=v.succ from congrArg Prod.fst h))
      (Fin.succ_injective k (show j.succ=w.succ from congrArg Prod.snd h))

theorem matrix_plant (M : Marks r k) (i : Fin r) (a : Cell (r+1) (k+1))
    (g B H : ℝ) (ha : a≠ordinary (i,M i)) :
    matrix M none g B H a.1 a.2 = matrix M (some i) g B H a.1 a.2 := by
  rcases a with ⟨x,y⟩
  revert ha
  refine Fin.cases (by intros; rfl) (fun u => ?_) x
  refine Fin.cases (by intros; rfl) (fun v => ?_) y
  intro ha
  simp only [matrix,Fin.cases_succ,ne_eq,reduceCtorEq,not_false_eq_true,true_and,Option.some.injEq]
  split_ifs <;> simp_all [ordinary]

theorem matrix_locality (M : Marks r k) (i : Fin r) (v : Fin k) (a : Cell (r+1) (k+1))
    (g B H : ℝ) (h₁ : a≠ordinary (i,M i)) (h₂ : a≠ordinary (i,v)) :
    matrix M none g B H a.1 a.2 = matrix (update M i v) none g B H a.1 a.2 := by
  rcases a with ⟨x,y⟩
  revert h₁ h₂
  refine Fin.cases (by intros; rfl) (fun u => ?_) x
  refine Fin.cases (by intros; rfl) (fun w => ?_) y
  intro h₁ h₂
  by_cases h : u=i
  · subst u
    have ne₁ : M i≠w := by rintro rfl; exact h₁ rfl
    have ne₂ : v≠w := by rintro rfl; exact h₂ rfl
    simp [matrix,ne₁,ne₂]
  · simp [matrix,update_of_ne h]

def mixture (i : Fin r) (t : ℝ) : Fin (r+1) → ℝ :=
  Fin.cases (1-t) (fun u => if u=i then t else 0)

def anchor (j : Fin (k+1)) : ℝ := if j=0 then 1 else 0

theorem mixture_strategy (i : Fin r) {t : ℝ} (ht : 0≤t) (hle : t≤1) : IsStrategy (mixture i t) := by
  refine ⟨Fin.cases (by simpa [mixture]) (fun u => by simp [mixture]; split_ifs <;> positivity),?_⟩
  rw [Fin.sum_univ_succ]; simp [mixture]

theorem anchor_strategy : IsStrategy (anchor (k:=k)) := by
  refine ⟨fun i => by unfold anchor; split_ifs <;> norm_num,?_⟩
  simp [anchor]

theorem row_anchor (M : Marks r k) (i : Fin r) (g B H : ℝ) (x : Fin (r+1)) :
    rowPay (matrix M (some i) g B H) anchor x = matrix M (some i) g B H x 0 := by
  simp [rowPay,anchor,mul_ite]

theorem mixture_column (M : Marks r k) (i : Fin r) (t g B H : ℝ) (j : Fin (k+1)) :
    colPay (matrix M (some i) g B H) (mixture i t) j =
      (1-t)*matrix M (some i) g B H 0 j+t*matrix M (some i) g B H i.succ j := by
  unfold colPay
  rw [Fin.sum_univ_succ]
  simp [mixture,ite_mul]

theorem mixture_security (M : Marks r k) (i : Fin r) {t g B H : ℝ}
    (ht : 0≤t) (hg : 0≤g) (big : 2*g≤t*B) (j : Fin (k+1)) :
    -t*g ≤ colPay (matrix M (some i) g B H) (mixture i t) j := by
  rw [mixture_column]
  refine Fin.cases (by simp [matrix]) (fun v => ?_) j
  simp [matrix]; nlinarith [mul_nonneg ht hg]

/-- A fixed security strategy bounds every column payoff of any valid report. -/
theorem guaranteed_column {n m : ℕ} {A : Board n m} {ε v : ℝ}
    {p x : Fin n→ℝ} {q : Fin m→ℝ} (g : Good A ε p q) (hx : IsStrategy x)
    (safe : ∀ j, v≤colPay A x j) (j : Fin m) : v-2*ε ≤ colPay A p j := by
  have low : v≤∑ i, x i*rowPay A q i := by
    rw [expectedPay_comm]
    calc
      v = ∑ j, v*q j := by rw [←Finset.mul_sum,g.2.1.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (safe j) (g.2.1.1 j))
  have upper : (∑ i, x i*rowPay A q i) ≤ baseline A p q + ε := by
    calc
      _ ≤ ∑ i, x i*(baseline A p q + ε) := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (by linarith [g.2.2.1 i]) (hx.1 i))
      _ = _ := by rw [←Finset.sum_mul,hx.2,one_mul]
  linarith [g.2.2.2 j]

private def marked (M : Marks r k) (i : Fin r) (p : Fin (r+1)→ℝ) (j : Fin k) :=
  ∑ v, if v≠i ∧ M v=j then p v.succ else 0

private theorem col_eq (M : Marks r k) (i : Fin r) (p : Fin (r+1)→ℝ) (g B H : ℝ) (j : Fin k) :
    colPay (matrix M (some i) g B H) p j.succ =
      -g*p 0+B*(∑ v : Fin r,p v.succ)-(H+B)*marked M i p j := by
  unfold colPay marked
  rw [Fin.sum_univ_succ,Finset.mul_sum,Finset.mul_sum,add_sub_assoc,←Finset.sum_sub_distrib]
  simp only [matrix,Fin.cases_zero,Fin.cases_succ,ne_eq,Option.some.injEq,mul_neg,neg_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro v _
    split_ifs <;> ring

/-- Every valid report strictly identifies the secret as its heaviest ordinary
row, even if the total ordinary-row mass is very small. -/
theorem secret_heaviest (M : Marks r k) (i : Fin r) {t g B H ε : ℝ}
    (he : 0<ε) (ht : 0≤t) (ht1 : t≤1) (hg : 4*ε<g) (tg : t*g≤ε)
    (hB : 0≤B) (large : 2*g≤t*B) (hH : 4*(k:ℝ)*(B+g)≤H) [NeZero k]
    {p : Fin (r+1)→ℝ} {q : Fin (k+1)→ℝ} (good : Good (matrix M (some i) g B H) ε p q)
    {v : Fin r} (distinct : v≠i) : p v.succ < p i.succ := by
  let x := ∑ j : Fin r, p j.succ
  have hx : p 0+x=1 := (Fin.sum_univ_succ p).symm.trans good.1.2
  have gp : 0≤g := by linarith
  have col (j : Fin k) := guaranteed_column good (mixture_strategy i ht ht1) (mixture_security M i ht gp large) j.succ
  have upper j : (H+B)*marked M i p j ≤ (B+g)*x-g+3*ε := by
    have c := col j; rw [col_eq] at c; change _ ≤ -g*p 0+B*x-_ at c
    nlinarith [congrArg (fun y => g*y) hx]
  have sum : (∑ j : Fin k, marked M i p j) = x - p i.succ := by
    unfold marked
    rw [Finset.sum_comm]
    simp_rw [show ∀ j : Fin r, (∑ v : Fin k, if j≠i ∧ M j=v then p j.succ else 0)
        = (if j=i then 0 else p j.succ) by intro j; by_cases h : j=i <;> simp [h]]
    simp [x,Finset.sum_ite,Finset.filter_ne',Finset.sum_erase_eq_sub]
  have sumU := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => upper j)
  rw [←Finset.mul_sum,sum] at sumU
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sumU
  have rest : p v.succ ≤ x-p i.succ := by
    have sub : (∑ i' ∈ ({i,v}:Finset (Fin r)),p i'.succ) ≤ x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => good.1.1 j.succ)
    simpa [distinct.symm,le_sub_iff_add_le,add_comm] using sub
  have nr := (good.1.1 v.succ).trans rest
  have ks : 0<(k:ℝ) := by exact_mod_cast NeZero.pos k
  have param : 0< (k:ℝ)*(B+g) := mul_pos ks (by linarith)
  have small : (k:ℝ)*(B+g)*(4*(x-p i.succ)) < (k:ℝ)*(B+g)*x := by
    nlinarith [mul_le_mul_of_nonneg_right hH nr,mul_nonneg hB nr,
      mul_pos ks (show 0<g-3*ε by linarith)]
  have h := (mul_lt_mul_iff_of_pos_left param).mp small
  linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

