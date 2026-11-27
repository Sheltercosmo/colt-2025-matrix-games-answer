import MatrixGames.GaussianGameFluctuations

namespace GameUniqueness.GridBudget
open MeasureTheory ProbabilityTheory Filter Real Set GaussianExclusion

private noncomputable def base (r : ℝ) := (1+r/2)/(r/2)
private theorem base_one {r : ℝ} (hr : 0<r) : 1 ≤ base r :=
  (le_div_iff₀ (half_pos hr)).mpr (by linarith)

theorem entropy_budget {m ρ r : ℝ} (hm : 0<m) (hρ : 0<ρ) (hr : 0<r) :
    ∃ B > (0:ℝ), ∀ N : ℕ, 0 < N → ∀ i j : ℕ, 0 < i → 0 < j →
      (i:ℝ)≤((1+ρ/2)/(ρ/2))^N → (j:ℝ)≤((1+r/2)/(r/2))^N+1 →
      (log i+log j)/(B*sqrt N) ≤ (m/4)*sqrt N := by
  let u := base ρ
  let v := base r
  let A := log u+log v+log 2+1
  have hu : 1≤u := base_one hρ
  have hv : 1≤v := base_one hr
  have ha : 0<A := by dsimp [A]; linarith [log_nonneg hu,log_nonneg hv,log_pos (by norm_num : 1<(2:ℝ))]
  let B := 4*A/m
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro N hN i j hi hj hit hjt
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast hN
  have li := Real.log_le_log (by exact_mod_cast hi : 0<(i:ℝ)) (show (i:ℝ) ≤ u^N from hit)
  have lj := Real.log_le_log (by exact_mod_cast hj : 0<(j:ℝ)) (hjt.trans (show v^N+1≤2*v^N by linarith [one_le_pow₀ hv (n:=N)]))
  rw [log_pow] at li
  rw [log_mul (by norm_num) (pow_pos (zero_lt_one.trans_le hv) N).ne',log_pow] at lj
  apply (div_le_iff₀ (mul_pos hB (sqrt_pos.mpr hn))).mpr
  have eqn : (m/4)*sqrt N*(B*sqrt N)=(N:ℝ)*A := by
    rw [show (m/4)*sqrt N*(B*sqrt N)=(m*B/4)*(sqrt N)^2 by ring,sq_sqrt hn.le]
    dsimp [B]; field_simp; ring
  rw [eqn]
  have s := mul_le_mul_of_nonneg_right hn1 (log_nonneg (by norm_num : 1≤(2:ℝ)))
  dsimp [A]
  nlinarith only [li,lj,s,hn.le]

theorem power_budget {m : ℝ} (hm : 0<m) (c d : ℝ) :
    ∀ᶠ n : ℕ in atTop, let N := n+1
      d+c*(N:ℝ)^(3/10:ℝ)≤(m/4)*sqrt N := by
  let grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have g (a : ℝ) (ha : 0<a) := ((tendsto_rpow_atTop ha).comp grow).const_mul_atTop
    (show 0<m/8 by positivity)
  filter_upwards [(g (1/2) (by norm_num)).eventually_ge_atTop d,
    (g (1/5) (by norm_num)).eventually_ge_atTop c] with n hd hc
  let N := n+1
  have pos : 0<(N:ℝ) := by exact_mod_cast Nat.succ_pos n
  change c≤(m/8)*(N:ℝ)^(1/5:ℝ) at hc
  change d≤(m/8)*(N:ℝ)^(1/2:ℝ) at hd
  rw [←sqrt_eq_rpow] at hd
  have eqn : (N:ℝ)^(1/5:ℝ)*(N:ℝ)^(3/10:ℝ)=sqrt N := by
    rw [←rpow_add pos,sqrt_eq_rpow]; norm_num
  have h := mul_le_mul_of_nonneg_right hc (rpow_nonneg pos.le (3/10:ℝ))
  rw [mul_assoc,eqn] at h
  change d+c*(N:ℝ)^(3/10:ℝ)≤(m/4)*sqrt N
  linarith

end GameUniqueness.GridBudget
