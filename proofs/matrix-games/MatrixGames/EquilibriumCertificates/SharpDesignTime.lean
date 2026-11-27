import MatrixGames.EquilibriumCertificates.UnilateralDesign

/-! # Sharp Gaussian design time at a constant matrix -/
open EquilibriumCertificates
namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

/-- The instance's continuous-design characteristic is the infimum over all
strict recommendations in the original game. -/
def designCharacteristic [DecidableEq R] [DecidableEq C] (A : R → C → ℝ) (ε η : ℝ) : ℝ≥0∞ :=
  ⨅ x : StrictAnswer A ε, fixedDesignTime η x

omit [Fintype R] in
private theorem constant_rowPay (a : ℝ) {q : C → ℝ} (hq : IsStrategy q) (i : R) :
    rowPay (fun _ _ => a) q i = a := by simp [rowPay, ←Finset.mul_sum,hq.2]

omit [Fintype C] in
private theorem constant_colPay (a : ℝ) {p : R → ℝ} (hp : IsStrategy p) (j : C) :
    colPay (fun _ _ => a) p j = a := by simp [colPay, ←Finset.sum_mul,hp.2]

private theorem constant_value (a : ℝ) {p : R → ℝ} {q : C → ℝ} (hp : IsStrategy p) (hq : IsStrategy q) :
    baseline (fun _ _ => a) p q = a := by simp [baseline,constant_rowPay a hq,←Finset.sum_mul,hp.2]

private theorem unit_if_pure [DecidableEq I] {p : I → ℝ} (hp : IsStrategy p) {i : I} (hi : ¬p i<1) (k : I) :
    unitWeight i k=p k := by
  have le := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  rw [hp.2] at le
  have eq := le_antisymm le (le_of_not_gt hi)
  by_cases h : k=i
  · subst k; simp [unitWeight,eq]
  · have b : ∑ j∈({k,i}:Finset I), p j ≤ ∑ j, p j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ => hp.1 j)
    simp [h,eq,hp.2] at b
    simp [unitWeight,h,le_antisymm b (hp.1 k)]

private theorem variance_times (w d : I → ℝ) (v : ℝ) :
    designVariance w (fun i => v*d i) = v^2*designVariance w d := by
  simp only [designVariance,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

variable [DecidableEq R] [DecidableEq C]
private theorem norm_row_const (a ε : ℝ) (x : StrictAnswer (fun (_:R) (_:C) => a) ε) (i : R) :
    normalizedDeviation x (.inl i) = fun c => (1/ε)*rowDeviation x.p x.q i c := by
  funext c
  have h : rowSlack (fun _ _ => a) ε x.p x.q i = ε := by
    rw [rowSlack,constant_value a x.rowStrategy x.colStrategy, constant_rowPay a x.colStrategy]; ring
  by_cases hi : x.p i<1
  · simp [normalizedDeviation,rowScale,h,hi]
  · simp [normalizedDeviation,rowScale,hi,rowDeviation,unit_if_pure x.rowStrategy hi]

private theorem norm_col_const (a ε : ℝ) (x : StrictAnswer (fun (_:R) (_:C) => a) ε) (j : C) :
    normalizedDeviation x (.inr j) = fun c => (1/ε)*colDeviation x.p x.q j c := by
  funext c
  have h : colSlack (fun _ _ => a) ε x.p x.q j = ε := by
    rw [colSlack,constant_value a x.rowStrategy x.colStrategy, constant_colPay a x.rowStrategy]; ring
  by_cases hj : x.q j<1
  · simp [normalizedDeviation,colScale,h,hj]
  · simp [normalizedDeviation,colScale,hj,colDeviation,unit_if_pure x.colStrategy hj]

omit [DecidableEq C] in
private theorem product_row_variance {p : R → ℝ} {q : C → ℝ} (hp : IsStrategy p) (hq : IsStrategy q)
    (pp : ∀ i, 0<p i) (qp : ∀ j, 0<q j) (i : R) :
    designVariance (fun c : R×C => p c.1 * q c.2) (rowDeviation p q i) = 1/p i-1 := by
  rw [designVariance,Fintype.sum_prod_type]
  have e (k : R) (j : C) : (rowDeviation p q i (k,j))^2/(p k*q j) =
      ((unitWeight i k-p k)^2 / p k)*q j := by
    unfold rowDeviation; field_simp [(pp k).ne',(qp j).ne']; ring
  simp_rw [e,←Finset.mul_sum,hq.2,mul_one]
  have h k : (unitWeight i k-p k)^2 / p k = p k + if k=i then 1/p k-2 else 0 := by
    by_cases eq : k=i
    · subst k; simp only [unitWeight,if_pos rfl,ite_true]; field_simp [(pp i).ne']; ring
    · simp only [unitWeight,if_neg eq,zero_sub,neg_sq,add_zero]; field_simp [(pp k).ne']; ring
  simp_rw [h,Finset.sum_add_distrib,hp.2]
  simp; ring

omit [DecidableEq R] in
private theorem transpose_variance (w : R×C → ℝ) (p : R → ℝ) (q : C → ℝ) (j : C) :
    designVariance (fun c : C×R => w c.swap) (rowDeviation q p j) =
      designVariance w (colDeviation p q j) := by
  simp only [designVariance,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  unfold rowDeviation colDeviation; dsimp; ring

omit [DecidableEq C] in
private theorem raw_row_lower [Nonempty R] [Nonempty C] (w : R×C → ℝ) (hw : ∀ k, 0<w k)
    (budget : ∑ k, w k = 1) (p : R → ℝ) {q : C → ℝ} (hq : IsStrategy q) {T : ℝ}
    (bound : ∀ i, designVariance w (rowDeviation p q i) ≤ T) : (Fintype.card R:ℝ)-1 ≤ T := by
  let u i := ∑ j:C, w (i,j)
  let d := (Fintype.card R:ℝ)
  have hd : 0<d := by dsimp [d]; exact_mod_cast Fintype.card_pos (α:=R)
  have hd' : 1≤d := by dsimp [d]; exact_mod_cast Fintype.card_pos (α:=R)
  have up i : 0<u i := Finset.sum_pos (fun _ _ => hw _) Finset.univ_nonempty
  have us : ∑ i, u i=1 := by rw [←budget,Fintype.sum_prod_type]
  have cauchy i b : (unitWeight i b-p b)^2/(u b) ≤ ∑ j:C, (rowDeviation p q i (b,j))^2/w (b,j) := by
    have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun j => rowDeviation p q i (b,j))
      (fun j _ => hw (b,j))
    simpa only [rowDeviation,←Finset.mul_sum,hq.2,mul_one] using h
  have hA i : ∑ b, (unitWeight i b-p b)^2/u b ≤ T := by
    refine (Finset.sum_le_sum (fun b _ => cauchy i b)).trans ?_
    simpa only [designVariance,Fintype.sum_prod_type] using bound i
  have one (b : R) : 1-1/d ≤ ∑ i, (unitWeight i b-p b)^2 := by
    have e i : (unitWeight i b-p b)^2 = (p b)^2 + if i=b then 1-2*p b else 0 := by
      by_cases h : i=b
      · subst i; simp [unitWeight]; ring
      · simp [unitWeight,h,Ne.symm h]
    simp_rw [e,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change 1-1/d ≤ d*(p b)^2+(1-2*p b)
    have nz : d*(p b - 1/d)^2 ≥ 0 := mul_nonneg hd.le (sq_nonneg _)
    have e' : d*(p b -1/d)^2 = d*(p b)^2-2*p b+1/d := by field_simp; ring
    linarith
  have invsum : d^2 ≤ ∑ b, 1/u b := by
    have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : R => (1:ℝ)) (fun i _ => up i)
    simpa [us,d] using h
  have en : 0≤1-1/d := sub_nonneg.mpr ((div_le_one hd).mpr hd')
  have sumle : (1-1/d)*d^2 ≤ d*T := calc
    _ ≤ (1-1/d)*∑ b, 1/u b := mul_le_mul_of_nonneg_left invsum en
    _ = ∑ b, (1-1/d)/u b := by rw [Finset.mul_sum]; simp [div_eq_mul_inv]
    _ ≤ ∑ b, (∑ i, (unitWeight i b-p b)^2)/u b := by
      exact Finset.sum_le_sum fun b _ => div_le_div_of_nonneg_right (one b) (up b).le
    _ = ∑ i, ∑ b, (unitWeight i b-p b)^2/u b := by simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
    _ ≤ ∑ _i:R, T := Finset.sum_le_sum fun i _ => hA i
    _ = _ := by simp [d]
  have e : (1-1/d)*d^2=d*(d-1) := by field_simp; ring
  rw [e] at sumle
  exact le_of_mul_le_mul_left sumle hd

omit [DecidableEq R] [DecidableEq C] in
private theorem bounds_nonempty [Nonempty R] [Nonempty C] (u : R ⊕ C → R×C → ℝ) :
    (achievableBounds u).Nonempty := by
  obtain ⟨w,hw,hb,hT⟩ := exists_positive_design u zero_lt_one
  exact ⟨_,w,hw,hb,hT⟩

theorem constant_design_lower [Nonempty R] [Nonempty C] (a η : ℝ) {ε : ℝ} (he : 0<ε)
    (x : StrictAnswer (fun (_:R) (_:C) => a) ε) :
    ENNReal.ofReal (2*η^2*max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)/ε^2) ≤ fixedDesignTime η x := by
  unfold fixedDesignTime
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_csInf (bounds_nonempty _)
  rintro T ⟨w,hw,hb,hT⟩
  have mul (s : ℝ) (h : (1/ε)^2 * s ≤ T) : s ≤ T*ε^2 := by
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg ε)
    apply le_trans (le_of_eq ?_) hh
    field_simp
  have row := raw_row_lower w hw hb x.p x.colStrategy (T:=T*ε^2) (fun i => by
    have h := hT (.inl i); rw [norm_row_const,variance_times] at h; exact mul _ h)
  let w' := fun c : C×R => w c.swap
  have hb' : ∑ k, w' k = 1 := by simpa only [w',Fintype.sum_prod_type_right] using
    (show ∑ i, ∑ j, w (i,j) = 1 by simpa only [Fintype.sum_prod_type] using hb)
  have col := raw_row_lower w' (fun _ => hw _) hb' x.q x.rowStrategy (T:=T*ε^2) (fun j => by
    have h := hT (.inr j); rw [norm_col_const,variance_times] at h
    rw [transpose_variance]; exact mul _ h)
  exact (div_le_iff₀ (sq_pos_of_pos he)).mpr (max_le row col)

/-- The exact product-design variance bound for any strictly positive candidate
in an arbitrary matrix, with the convention for identically zero deviations. -/
theorem product_design_time_upper [Nonempty R] [Nonempty C] {A : R → C → ℝ} {ε : ℝ}
    (x : StrictAnswer A ε) (η : ℝ) (pp : ∀ i, 0<x.p i) (qp : ∀ j, 0<x.q j) {M : ℝ}
    (rows : ∀ i, (rowScale x i)^2 * (1/x.p i-1) ≤ M)
    (cols : ∀ j, (colScale x j)^2 * (1/x.q j-1) ≤ M) :
    fixedDesignTime η x ≤ ENNReal.ofReal (2*η^2*M) := by
  let w := fun c : R×C => x.p c.1*x.q c.2
  have hw c : 0<w c := mul_pos (pp _) (qp _)
  have hs : ∑ c, w c = 1 := by
    simp only [w,Fintype.sum_prod_type,←Finset.mul_sum,x.colStrategy.2,mul_one,x.rowStrategy.2]
  have vari : ∀ k, designVariance w (normalizedDeviation x k) ≤ M := by
    intro k; cases k with
    | inl i =>
      change designVariance w (fun c => rowScale x i * rowDeviation x.p x.q i c) ≤ _
      rw [variance_times,product_row_variance x.rowStrategy x.colStrategy pp qp]; exact rows i
    | inr j =>
      change designVariance w (fun c => colScale x j * colDeviation x.p x.q j c) ≤ _
      rw [variance_times,←transpose_variance]
      have e : (fun c : C×R => w c.swap) = (fun c => x.q c.1*x.p c.2) := by
        funext c; exact mul_comm _ _
      rw [e,product_row_variance x.colStrategy x.rowStrategy qp pp]; exact cols j
  apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left _ (by positivity : 0≤2*η^2))
  apply csInf_le _ (show M ∈ achievableBounds _ from ⟨w,hw,hs,vari⟩)
  refine ⟨0,?_⟩
  rintro T ⟨v,hv,_,bound⟩
  exact (Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hv i).le)).trans
    (bound (Sum.inl (Classical.choice ‹Nonempty R›)))

private def flat (I : Type*) [Fintype I] (_ : I) : ℝ := 1/Fintype.card I

private theorem flat_positive [Nonempty I] (i : I) : 0<flat I i :=
  div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)

private theorem flat_strategy (I : Type*) [Fintype I] [Nonempty I] : IsStrategy (flat I) := by
  refine ⟨fun i => (flat_positive i).le,?_⟩
  simp [flat,←Nat.cast_smul_eq_nsmul ℝ, Fintype.card_ne_zero]

/-- Constant matrices attain the sharp fixed-design characteristic, including
the singleton dimensions. The result optimizes over all strict answers. -/
theorem constant_design_characteristic (R C : Type*) [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] [Nonempty R] [Nonempty C] (a η : ℝ) {ε : ℝ} (he : 0<ε) :
    designCharacteristic (fun (_:R) (_:C) => a) ε η =
      ENNReal.ofReal (2*η^2*max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)/ε^2) := by
  apply le_antisymm _ (le_iInf (constant_design_lower a η he))
  let A : R → C → ℝ := fun _ _ => a
  let p := flat R
  let q := flat C
  have hp : IsStrategy p := flat_strategy R
  have hq : IsStrategy q := flat_strategy C
  have r i : rowSlack A ε p q i = ε := by
    simp only [A,rowSlack,constant_value a hp hq,constant_rowPay a hq]; ring
  have c j : colSlack A ε p q j = ε := by
    simp only [A,colSlack,constant_value a hp hq,constant_colPay a hp]; ring
  let x : StrictAnswer A ε := ⟨p,q,hp,hq,fun i _ => (r i).symm ▸ he,fun j _ => (c j).symm ▸ he⟩
  let k := max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)
  have zero : 0≤k := by
    apply le_trans _ (le_max_left _ _)
    exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α:=R))
  refine (iInf_le (fun y : StrictAnswer A ε => fixedDesignTime η y) x).trans ?_
  rw [mul_div_assoc]
  apply product_design_time_upper x η (fun i => flat_positive i) (fun j => flat_positive j) (M:=k/ε^2)
  · intro i; change (if p i<1 then 1/rowSlack A ε p q i else 0)^2*(1/p i-1) ≤ _
    rw [r]; split
    · simp only [p,flat,one_div_one_div,div_pow,one_pow,one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · simp [div_nonneg zero (sq_nonneg ε)]
  · intro j; change (if q j<1 then 1/colSlack A ε p q j else 0)^2*(1/q j-1) ≤ _
    rw [c]; split
    · simp only [q,flat,one_div_one_div,div_pow,one_pow,one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · simp [div_nonneg zero (sq_nonneg ε)]

end
end GameUniqueness.EquilibriumCertificates
