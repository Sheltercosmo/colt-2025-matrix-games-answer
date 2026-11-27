import MatrixGames.EquilibriumCertificates.RectangularSaddlePacking
import MatrixGames.EquilibriumCertificates.WorstPointwiseCost
import MatrixGames.EquilibriumCertificates.PairedActionCoverage

/-! # Statistical cost of the flat matrix under arbitrarily small success probability

The packing dimension is twice the dimension of the smaller simplex. Its
spacing gives the power of the success probability in the all-confidence
lower bound. The Gaussian experiments in the packing are allowed by the
original sub-Gaussian observation model.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open Real
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m d : ℕ}

private theorem grid_calibration (hd : 0<d) {a : ℝ} (ha : 0<a) (ha' : a≤1) :
    ∃ J : ℕ, 0<J ∧ 4≤(J:ℝ)^(2*d)*a ∧ (J:ℝ)^2*a^((d:ℝ)⁻¹)≤16 := by
  let k := 2*d
  have hk : k≠0 := by dsimp [k]; omega
  let u := a^((k:ℝ)⁻¹)
  have up : 0<u := Real.rpow_pos_of_pos ha _
  have uone : u≤1 := Real.rpow_le_one ha.le ha' (by positivity)
  have uid : u^k=a := Real.rpow_inv_natCast_pow ha.le hk
  have usq : u^2=a^((d:ℝ)⁻¹) := by
    rw [← Real.rpow_natCast]
    unfold u
    rw [←Real.rpow_mul ha.le]
    congr 1
    dsimp [k]; push_cast; field_simp
  let J := ⌈2/u⌉₊
  have jlo : 2/u≤(J:ℝ) := Nat.le_ceil _
  have jhi : (J:ℝ)<2/u+1 := Nat.ceil_lt_add_one (by positivity)
  have jl := (div_le_iff₀ up).mp jlo
  have ju := mul_lt_mul_of_pos_right jhi up
  rw [add_mul,div_mul_cancel₀ _ up.ne',one_mul] at ju
  refine ⟨J,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · change 4≤(J:ℝ)^k*a
    rw [←uid,←mul_pow]
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) jl k
    refine le_trans ?_ p
    have step : 2≤k := by dsimp [k]; omega
    exact (show (4:ℝ)=(2:ℝ)^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) step)
  · rw [←usq,←mul_pow]
    have nn : 0≤(J:ℝ)*u := by positivity
    nlinarith only [sq_le_sq' (by linarith : -(4:ℝ)≤(J:ℝ)*u) (show (J:ℝ)*u≤4 by linarith)]

/-- The packing term on the original rectangle, valid across all success probabilities. -/
theorem flat_success_power {c : ℝ≥0} {ε δ : ℝ} (hc : 0<c) (he : 0<ε)
    (hδ : 0≤δ) (hδ' : δ<1) (hd : 0<d) (hn : d+1≤n) (hm : d+1≤m) :
    ENNReal.ofReal ((c:ℝ)*(1-δ)*(1-δ)^((d:ℝ)⁻¹) /
      (131072*(d+1:ℝ)^6*ε^2)) ≤ pointwise (0 : Fin n→Fin m→ℝ) c ε δ := by
  let a := 1-δ
  have ap : 0<a := by dsimp [a]; linarith
  obtain ⟨J,hj,many,bound⟩ := grid_calibration hd ap (by dsimp [a]; linarith)
  have hp : 0<Real.sqrt (c:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  let e := ε/Real.sqrt c
  have ep : 0<e := div_pos he hp
  have q := RareEvents.Interior.zero_grid hn hm ep hδ hδ' hj many
  have norm : normalizedBoard (0:Fin n→Fin m→ℝ) c = 0 := by ext; simp [normalizedBoard]
  rw [←pointwise_normalize _ hc,norm]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) q
  change (c:ℝ)*a*a^((d:ℝ)⁻¹)/(131072*(d+1:ℝ)^6*ε^2) ≤ a/(8*RareEvents.Interior.height d J e ^2)
  have ht : RareEvents.Interior.height d J e = 32*(d+1:ℝ)^3*e*J := by
    unfold RareEvents.Interior.height RareEvents.Interior.scale; ring
  rw [ht,div_le_div_iff₀ (by positivity) (by positivity)]
  have scale_eq : (c:ℝ)*e^2 = ε^2 := by dsimp [e]; rw [div_pow,Real.sq_sqrt c.coe_nonneg]; field_simp
  have t := mul_le_mul_of_nonneg_left bound
    (show 0≤8192*a*(d+1:ℝ)^6*((c:ℝ)*e^2) by positivity)
  calc _ = (8192*a*(d+1:ℝ)^6*((c:ℝ)*e^2))*((J:ℝ)^2*a^((d:ℝ)⁻¹)) := by ring
       _ ≤ _ := t
       _ = _ := by rw [scale_eq]; ring


/-- The statistical and unavoidable first-query costs hold simultaneously
on the zero matrix throughout the entire confidence range. -/
theorem all_confidence_flat_lower [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {c : ℝ≥0} {ε δ : ℝ} (hc : 0<c) (he : 0<ε) (hδ : 0<δ) (hδ' : δ<1) :
    let d := min n m - 1
    ENNReal.ofReal (1-δ) +
      ENNReal.ofReal ((c:ℝ)/ε^2*(1-δ)^((d:ℝ)⁻¹)*log (1/δ)) ≤
      (1 + 8*ENNReal.ofReal extractionConstant + ENNReal.ofReal (1310720*(d+1:ℝ)^6)) *
        pointwise (0 : Fin n→Fin m→ℝ) c ε δ := by
  let d := min n m - 1
  have nn : 2≤n := Fin.nontrivial_iff_two_le.mp inferInstance
  have mm : 2≤m := Fin.nontrivial_iff_two_le.mp inferInstance
  have hk : d+1 = min n m := by dsimp [d]; omega
  have dp : 0<d := by dsimp [d]; omega
  let T := pointwise (0 : Fin n→Fin m→ℝ) c ε δ
  let K := 1310720*(d+1:ℝ)^6
  let C := ENNReal.ofReal extractionConstant
  let v := (1-δ)^((d:ℝ)⁻¹)
  let L := log (1/δ)
  have vp : 0<v := Real.rpow_pos_of_pos (sub_pos.mpr hδ') _
  have vl : v≤1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have lp : 0<L := Real.log_pos ((one_lt_div hδ).mpr hδ')
  have coeff : 0≤(c:ℝ)/ε^2 := by positivity
  have covered : ENNReal.ofReal (1-δ) ≤ T := by
    rw [ENNReal.ofReal_sub 1 hδ.le,ENNReal.ofReal_one]
    apply le_trans _ (pointwise_ge_paired_action_coverage (0 : Fin n→Fin m→ℝ) c ε δ)
    apply le_mul_of_one_le_left' (le_max_of_le_left ?_)
    exact_mod_cast (show 1 ≤ n/2 by omega)
  have stat : ENNReal.ofReal (((c:ℝ)/ε^2)*v*L) ≤ (8*C+ENNReal.ofReal K)*T := by
    rcases le_or_gt δ (1/10) with h|h
    · have name := flat_statistical_cost (n:=n) (m:=m) hc he hδ h
      have cmp : ((c:ℝ)/ε^2)*v ≤ (c:ℝ)*((n:ℝ)+m)/ε^2 := by
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (sq_pos_of_pos he)]
        have nr : 2≤(n:ℝ) := by exact_mod_cast nn
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) m]) c.coe_nonneg
      rw [mul_comm _ L,ENNReal.ofReal_mul lp.le]
      exact ((mul_le_mul_left' (ENNReal.ofReal_le_ofReal cmp) _).trans name).trans
        (mul_le_mul_right' le_self_add _)
    · have base := flat_success_power hc he hδ.le hδ' dp
          (hk.le.trans (min_le_left _ _)) (hk.le.trans (min_le_right _ _))
      have kpos : 0<K := by dsimp [K]; positivity
      have log_bd : L≤10*(1-δ) := by
        have a := Real.log_le_sub_one_of_pos (one_div_pos.mpr hδ)
        have b : 1/δ-1=(1-δ)/δ := by field_simp
        have z : 1-δ ≤ (10*(1-δ))*δ := by nlinarith [mul_nonneg (sub_nonneg.mpr hδ'.le) (show 0≤δ-1/10 by linarith)]
        exact a.trans (b.le.trans ((div_le_iff₀ hδ).mpr z))
      refine le_trans ?_ ((mul_le_mul_left' base (ENNReal.ofReal K)).trans (mul_le_mul_right' le_add_self _))
      rw [←ENNReal.ofReal_mul kpos.le]
      apply ENNReal.ofReal_le_ofReal
      calc ((c:ℝ)/ε^2)*v*L ≤ ((c:ℝ)/ε^2)*v*(10*(1-δ)) := mul_le_mul_of_nonneg_left log_bd (mul_nonneg coeff vp.le)
           _ = _ := by dsimp [K,v]; field_simp; ring
  change _ + ENNReal.ofReal (((c:ℝ)/ε^2)*v*L) ≤ (1+8*C+ENNReal.ofReal K)*T
  refine (add_le_add covered stat).trans_eq ?_
  ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

