import MatrixGames.ResidualMatrixNormBounds

/-! A finite Rademacher maximum bound indexed by distinct coefficient vectors. -/
namespace GameUniqueness.EquilibriumCertificates.ReportLottery
open Residual Contraction Real Finset
open scoped BigOperators
noncomputable section

def signed {I : Type*} [Fintype I] (b : I → Bool) (v : I → ℝ) :=
  ∑ i, if b i then v i else -v i

theorem signed_mgf {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) {rate : ℝ} (hb : ∀ i, |v i|≤1) :
    ∑ b : I → Bool, exp (rate*signed b v) ≤
      (Fintype.card (I → Bool):ℝ)*exp (Fintype.card I*rate^2/2) := by
  classical
  let u (i : I) (b : Bool) := if b then rate*v i else -(rate*v i)
  have ea b : rate*signed b v = ∑ i, u i (b i) := by
    unfold signed
    rw [mul_sum]
    apply sum_congr rfl; intro i _
    cases h : b i <;> simp [u,h]
  calc
    _ = ∏ i, ∑ b : Bool, exp (u i b) := by
      simp_rw [ea,Real.exp_sum]
      simpa only [Fintype.piFinset_univ] using (Finset.prod_univ_sum
        (fun _ : I => (Finset.univ : Finset Bool)) (fun i b => exp (u i b))).symm
    _ ≤ ∏ _ : I, (2*exp (rate^2/2)) := by
      apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
      intro i _
      have s := abs_le.mp (hb i)
      have sq : (v i)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr s.2) (show 0≤1+v i by linarith [s.1])]
      have q := mul_le_mul_of_nonneg_left sq (sq_nonneg rate)
      have d : (rate*v i)^2/2 ≤ rate^2/2 := by nlinarith only [q]
      have hh := (Real.cosh_le_exp_half_sq (rate*v i)).trans (exp_le_exp.mpr d)
      rw [cosh_eq] at hh
      simp only [Fintype.sum_bool,u,Bool.false_eq_true,if_true,if_false]
      linarith
    _ = _ := by
      simp only [Finset.prod_const,card_univ,mul_pow,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [← Real.exp_nat_mul]; congr 2; ring

/-- The soft maximum may be counted once per distinct samplewise vector. -/
theorem sign_mean_peak_bound {T : Type*} [Fintype T] [Nonempty T] {N : ℕ}
    (v : Fin N → T → ℝ) (W : Finset (Fin N → ℝ)) (hit : ∀ t, (fun i => v i t)∈W)
    (bound : ∀ w ∈ W, ∀ i, |w i|≤1) (u rate : ℝ) (hl : 0<rate) :
    signMean peak (List.ofFn v) 0 ≤ u + W.card*exp (-rate*u+N*rate^2/2)/rate := by
  classical
  let avg := (2:ℝ)^N
  have apos : 0<avg := by dsimp [avg]; positivity
  let f (b : Fin N → Bool) := peak fun t => signed b (fun i => v i t)
  have e : avg*signMean peak (List.ofFn v) 0 = ∑ b, f b := by
    rw [show avg=(2:ℝ)^N from rfl,signMean_explicit]
    apply sum_congr rfl; intro b _
    apply congrArg peak; funext t
    simp only [Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply,signed]
    apply sum_congr rfl; intro i _; cases h : b i <;> simp [h]
  have one (b) : rate*(f b-u) ≤ exp (-rate*u)*(∑ w ∈ W,exp (rate*signed b w)) := by
    obtain ⟨t,_,ht⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (fun t => signed b (fun i => v i t))
    change f b = _ at ht
    have lin : rate*(f b-u) ≤ exp (rate*(f b-u)) := by linarith only [Real.add_one_le_exp (rate*(f b-u))]
    apply lin.trans
    rw [show rate*(f b-u)= -rate*u + rate*f b by ring,Real.exp_add,ht]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun w _ => (exp_pos (rate*signed b w)).le) (hit t)) (exp_pos _).le
  have totals := sum_le_sum (s:=univ) (fun b _ => one b)
  rw [←mul_sum,sum_sub_distrib,←e,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_sum,sum_comm] at totals
  have mg (w) (hw : w∈W) : ∑ b : Fin N → Bool, exp (rate*signed b w) ≤ avg*exp (N*rate^2/2) := by
    simpa only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,avg] using signed_mgf (rate:=rate) w (bound w hw)
  have sm := (sum_le_sum mg)
  rw [sum_const,nsmul_eq_mul] at sm
  have hh := totals.trans (mul_le_mul_of_nonneg_left sm (exp_pos _).le)
  change rate*(avg*signMean peak (List.ofFn v) 0-avg*u) ≤ _ at hh
  rw [Real.exp_add]
  have hh' : avg*(rate*(signMean peak (List.ofFn v) 0-u)) ≤
      avg*(W.card*(exp (-rate*u)*exp (N*rate^2/2))) := by nlinarith only [hh]
  have rr := le_of_mul_le_mul_left hh' apos
  rw [←sub_le_iff_le_add',le_div_iff₀ hl]
  linarith only [rr]

end
end GameUniqueness.EquilibriumCertificates.ReportLottery
