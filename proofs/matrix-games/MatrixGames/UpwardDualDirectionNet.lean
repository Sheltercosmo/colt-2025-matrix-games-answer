import MatrixGames.HeavyCoordinateAuxiliaryLaw

namespace GameUniqueness.UpwardDualNet
open MeasureTheory ProbabilityTheory Real Residual Finset Set
open scoped BigOperators
/-- A one-sided quantized dual family. Rounding upward on nonnegative
scores and setting all other coordinates to zero eliminates any dependence
on the matrix operator norm. -/
theorem exists_net (N : ℕ) (hN : 0<N) {B η : ℝ} (hB : 0<B) (hη : 0<η) :
    ∃ Y : Finset (Fin N → ℝ), (0 : Fin N → ℝ)∈Y ∧
      Y.card ≤ (⌈B/η⌉₊+1)^N ∧
      (∀ y∈Y, energy y≤1 ∧ ∀ i,0≤y i ∧ y i≤(B+η)/sqrt N) ∧
      ∀ (v z : Fin N → ℝ), energy v=1 → (∀ i,0≤v i ∧ v i≤B/sqrt N) →
        ∃ y∈Y, dot v z/(1+η) ≤ dot y z := by
  classical
  let h := η/sqrt N
  have sn : 0<sqrt N := sqrt_pos.2 (by exact_mod_cast hN)
  have hp : 0<h := div_pos hη sn
  have p : 0<1+η := by linarith
  let M := ⌈B/η⌉₊
  let val := fun (c : Fin N → Fin (M+1)) (i : Fin N) => (c i : ℝ)*h/(1+η)
  let T := Finset.univ.image val
  let Y := T.filter fun y => energy y≤1 ∧ ∀ i,0≤y i ∧ y i≤(B+η)/sqrt N
  have card : Y.card ≤ (M+1)^N := (Finset.card_filter_le ..).trans ((card_image_le).trans_eq (by simp))
  refine ⟨Y,?_,card,fun _ hy => (mem_filter.mp hy).2,?_⟩
  · apply mem_filter.mpr
    have zz : val (fun _ => 0) = 0 := by ext i; simp [val]
    refine ⟨zz ▸ mem_image_of_mem _ (mem_univ _),?_⟩
    simp [energy,div_nonneg (add_nonneg hB.le hη.le) sn.le]
  intro v z unit cap
  let a := fun i => if 0≤z i then v i else 0
  have al (i) : 0≤a i := by dsimp [a]; split <;> simp [cap]
  have au (i) : a i≤v i := by dsimp [a]; split <;> simp [cap]
  let c := fun i => ⌈a i/h⌉₊
  have cb (i) : c i ≤ M := by
    apply Nat.ceil_le_ceil
    apply (div_le_div_iff₀ hp hη).2
    have u := (le_div_iff₀ sn).1 ((au i).trans (cap i).2)
    dsimp only [h]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ sn).2
    nlinarith only [mul_le_mul_of_nonneg_right u hη.le]
  let code := fun i => (⟨c i,Nat.lt_succ_of_le (cb i)⟩ : Fin (M+1))
  let r := fun i => (c i : ℝ)*h
  have lo (i) : a i≤r i := (div_le_iff₀ hp).1 (Nat.le_ceil _)
  have up (i) : r i ≤ v i+h := by
    have lim := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (al i) hp.le)).le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at lim
    exact lim.trans (add_le_add_right (au i) _)
  have rn (i) : 0≤r i := (al i).trans (lo i)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v (fun _ => 1)
  change _ ≤ length₂ v*length₂ (fun _ : Fin N => 1) at cs
  have ll : length₂ v=1 := by simp [length₂,unit]
  rw [ll,one_mul] at cs
  simp [length₂,energy] at cs
  have eu : energy (fun i => v i+h) = energy v + 2*h*(∑ i,v i) + N*h^2 := by
    simp only [energy,add_sq,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    congr 2
    apply Finset.sum_congr rfl; intros; ring
  have hr : energy r ≤ (1+η)^2 := by
    have hsq := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_pow_left₀ (rn i) (up i) 2)
    change energy r ≤ energy (fun i => v i+h) at hsq
    rw [eu,unit] at hsq
    have hs : h*sqrt N=η := div_mul_cancel₀ _ sn.ne'
    have hs2 := congrArg (fun x : ℝ => x^2) hs
    simp only [mul_pow,sq_sqrt (Nat.cast_nonneg N)] at hs2
    nlinarith only [hsq,hs,hs2,mul_le_mul_of_nonneg_left cs hp.le]
  let y := val code
  have ydef (i) : y i = r i/(1+η) := rfl
  have yu : energy y ≤ 1 := by
    simp only [energy,ydef,div_pow,←Finset.sum_div]
    exact (div_le_one (sq_pos_of_pos p)).2 hr
  have yc (i) : 0≤y i ∧ y i≤(B+η)/sqrt N := by
    rw [ydef]
    refine ⟨div_nonneg (rn i) p.le,?_⟩
    calc
      _ ≤ r i := div_le_self (rn i) (by linarith)
      _ ≤ B/sqrt N+h := (up i).trans (add_le_add_right (cap i).2 _)
      _ = _ := (add_div ..).symm
  refine ⟨y,mem_filter.mpr ⟨mem_image_of_mem val (mem_univ code),yu,yc⟩,?_⟩
  simp only [dot,Finset.sum_div,ydef,div_mul_eq_mul_div]
  apply sum_le_sum; intro i _
  apply div_le_div_of_nonneg_right _ p.le
  by_cases hpz : 0≤z i
  · exact mul_le_mul_of_nonneg_right (by simpa [a,hpz] using lo i) hpz
  · have zero : r i=0 := by simp [r,c,a,hpz]
    rw [zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (cap i).1 (le_of_not_ge hpz)
end GameUniqueness.UpwardDualNet
