import MatrixGames.EquilibriumCertificates.ScaleWindowComparison

/-! # Packing disjoint stopping windows under a common reference law -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators
noncomputable section

theorem named_cost_of_ratio {n m : ℕ} (P : Rule n m) (A : Fin n → Fin m → ℝ)
    {c : ℝ≥0} {ε δ r q : ℝ} (E : CellLaws A c) (hr : 0≤r)
    (ratio : ruleRatio P c ε δ ≤ ENNReal.ofReal r)
    (point : pointwise A c ε δ ≤ ENNReal.ofReal q) :
    expected P E ≤ ENNReal.ofReal (r*q) := by
  have bound := (named_ratio_le P A c ε δ).trans ratio
  have finite := point.trans_lt ENNReal.ofReal_lt_top
  have h := (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl finite.ne)).mp bound
  rw [ENNReal.ofReal_mul hr]
  exact (le_iSup (fun F : CellLaws A c => expected P F) E).trans (h.trans (mul_le_mul_left' point _))

theorem unit_scale_ratio_one {P : Rule 2 2} {ε δ : ℝ} (he : 0<ε) (hd : 0<δ) (small : δ≤1/10)
    (correct : globallyCorrect P 1 ε δ) : 1 ≤ ruleRatio P 1 ε δ := by
  let A := rowTiltBoard 1
  have H := (additive_pointwise_bounds (tiltRow 1) tiltColumn 0 0
    (fun i => by fin_cases i <;> norm_num [tiltRow]) (fun j => by fin_cases j <;> norm_num [tiltColumn])
    he hd (by norm_num : (0:ℝ≥0)<1) small).1
  have nz : pointwise A 1 ε δ≠0 := by
    intro zero
    change _ ≤ _ * pointwise A 1 ε δ at H
    rw [zero,mul_zero] at H
    norm_num at H
  have ft : pointwise A 1 ε δ≠⊤ := (le_trans (scale_pointwise_upper he (by norm_num : (0:ℝ)<1) le_rfl hd small)
    (le_refl _)).trans_lt ENNReal.ofReal_lt_top |>.ne
  have low : pointwise A 1 ε δ ≤ ⨆ E : CellLaws A 1,expected P E :=
    pointwise_le correct fun E => le_iSup (fun F : CellLaws A 1 => expected P F) E
  have e := ENNReal.div_self nz ft
  calc
        1 = pointwise A 1 ε δ / pointwise A 1 ε δ := e.symm
        _ ≤ _ := ENNReal.div_le_div_right low _
        _ ≤ _ := named_ratio_le P A 1 ε δ

set_option maxHeartbeats 1400000 in
/-- A continuum of possible payoff tilts creates disjoint decision windows
with positive probability under the same zero-tilt Gaussian experiment. -/
theorem scale_window_packing {ε δ R : ℝ} (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) (r1 : 1≤R)
    {P : Rule 2 2} (correct : globallyCorrect P 1 ε δ) (ratio : ruleRatio P 1 ε δ≤ENNReal.ofReal R)
    (N : ℕ) (range : ∀ j : Fin N, 16*ε^2*exp ((j:ℕ)*(1000000000*(R*log (1/δ)))) ≤ 1) :
    (N:ℝ)≤exp (1000000000*(R*log (1/δ))) := by
  let L := log (1/δ)
  have oneL : 1≤L := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    exact (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ)≤3)).trans ((le_div_iff₀ hd).mpr (by linarith))
  let v := R*L
  have v1 : 1≤v := (one_mul (1:ℝ)) ▸ mul_le_mul r1 oneL zero_le_one (by linarith)
  let G := 1000000000*v
  have Gp : 0<G := by dsimp [G]; linarith
  let u (j : Fin N) := exp ((j:ℕ)*G)
  have u1 j : 1≤u j := Real.one_le_exp (by positivity)
  have up j : 0<u j := exp_pos _
  let θ (j : Fin N) := 1/sqrt (u j)
  have θp j : 0<θ j := one_div_pos.mpr (sqrt_pos.mpr (up j))
  have θ1 j : θ j≤1 := (div_le_iff₀ (sqrt_pos.mpr (up j))).mpr (by simpa using Real.sqrt_le_sqrt (u1 j))
  have idθ j : (θ j)^2= 1/u j := by simp [θ,div_pow,Real.sq_sqrt (up j).le]
  have θe j : 4*ε ≤ θ j := by
    have b := (le_div_iff₀ (up j)).mpr (range j)
    rw [←idθ] at b
    nlinarith [sq_nonneg (4*ε-θ j),θp j]
  let l j := ⌊u j/200⌋₊
  let t j := ⌈2000000*v*u j⌉₊
  have tub j : (t j:ℝ) ≤ 2000001*v*u j := by
    have h := Nat.ceil_lt_add_one (show 0≤2000000*v*u j by positivity)
    change (⌈2000000*v*u j⌉₊:ℝ)≤_
    nlinarith [show 1≤v*u j from (one_mul (1:ℝ)) ▸ mul_le_mul v1 (u1 j) zero_le_one (by linarith)]
  have tlow j : 2000000*v*u j ≤ (t j:ℝ) := Nat.le_ceil _
  have lw j : (l j:ℝ) ≤ u j/200 := Nat.floor_le (by positivity)
  have le j : l j ≤ t j := by
    exact_mod_cast (lw j).trans (le_trans (by nlinarith only [mul_le_mul_of_nonneg_right v1 (up j).le,up j] : u j/200≤2000000*v*u j) (tlow j))
  have early j : (l j:ℝ)*(θ j)^2≤1/200 := by
    rw [idθ,mul_one_div]; apply (div_le_iff₀ (up j)).mpr; linarith [lw j]
  have named j : expected P (gaussianCells (rowTiltBoard (θ j))) < ENNReal.ofReal ((t j:ℝ)/10) := by
    apply (named_cost_of_ratio P _ (gaussianCells _) (by linarith : 0≤R) ratio
      (scale_pointwise_upper he (θp j) (θ1 j) hd small)).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by
      have pos : 0 < 2000000*v*u j := mul_pos (mul_pos (by norm_num) (by linarith)) (up j)
      linarith [tlow j])).mpr
    rw [idθ,div_div_eq_mul_div,div_one]
    change R*(138240*L*u j)<_
    have id : R*(138240*L*u j)=138240*v*u j := by dsimp [v]; ring
    rw [id]; nlinarith [tlow j,show 0<v*u j from mul_pos (by linarith) (up j)]
  have sep {i j : Fin N} (ij : i<j) : t i ≤ l j := by
    apply Nat.le_floor
    have more : (i:ℕ)+1≤(j:ℕ) := ij
    have expmore : u i*exp G ≤ u j := by
      rw [←exp_add]
      change exp ((i:ℕ)*G+G) ≤ exp ((j:ℕ)*G)
      apply exp_le_exp.mpr
      have cc : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast more
      nlinarith [mul_le_mul_of_nonneg_right cc Gp.le]
    have grow := add_one_le_exp G
    exact (tub i).trans ((le_div_iff₀ (by norm_num : (0:ℝ)<200)).mpr
      ((le_trans (by have h : 2000001*v*200≤exp G := (show 2000001*v*200≤G+1 by dsimp [G]; linarith).trans grow; nlinarith only [mul_le_mul_of_nonneg_left h (up i).le] :
        2000001*v*u i*200 ≤ u i*exp G) expmore)))
  let W j := timeWindow P (l j) (t j)
  let μ := law (gaussianCells (rowTiltBoard 0))
  have each (j : Fin N) : exp (-G) ≤ μ.real (W j) := by
    have mass := tilt_window_reference he (θe j) hd small correct (le j) (early j) (named j)
    rw [idθ,mul_one_div] at mass
    have upper := (div_le_iff₀ (up j)).mpr (show (t j:ℝ)≤2000001*v*u j from tub j)
    have ex : exp (-G)*exp 2 ≤ exp (-(3*((t j:ℝ)/u j/2)+4)) := by
      rw [←exp_add]; apply exp_le_exp.mpr; dsimp [G]; linarith
    have four : (4:ℝ)≤exp 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (show (2:ℝ)≤exp 1 by linarith [add_one_le_exp (1:ℝ)]) 2
      rw [←exp_nat_mul] at h; norm_num at h; exact h
    exact ((le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      ((mul_le_mul_of_nonneg_left four (exp_pos _).le).trans ex)).trans mass
  have dj : Pairwise (Disjoint on W) := by
    intro i j ne; rcases lt_or_gt_of_ne ne with less|more
    · exact timeWindow_disjoint P (sep less)
    · exact (timeWindow_disjoint P (sep more)).symm
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  rw [←measureReal_iUnion_fintype dj (fun j => timeWindow_measurable P (le j))] at sum
  have mass1 := (measureReal_mono (μ:=μ) (subset_univ (⋃ j, W j)))
  rw [measureReal_univ_eq_one] at mass1
  rw [exp_neg,←div_eq_mul_inv] at sum
  exact (div_le_iff₀ (exp_pos _)).mp (sum.trans mass1) |>.trans_eq (one_mul _)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

