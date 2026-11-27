import MatrixGames.EquilibriumCertificates.UniformReportLotteries

/-! A conservative entirely rational bound on the number of equally weighted reports. -/
namespace GameUniqueness.EquilibriumCertificates.ReportLottery
open Real MeasureTheory
open scoped BigOperators
noncomputable section

private theorem enough_of_factorial {n m N : ℕ} {γ : ℝ} (hg : 0<γ)
    (one : 1≤N) (first : 16/γ^2 ≤ N)
    (second : 2 * (2*(n+m:ℕ)+1:ℝ)^(n*m+1) * (n*m+2).factorial / (γ^2/32)^(n*m+2) ≤ N) :
    enough n m N γ := by
  let d := n*m+1
  let C : ℝ := 2*(n+m:ℕ)+1
  let a := γ^2/32
  have ha : 0<a := by dsimp [a]; positivity
  have rp : (0:ℝ)<N := by exact_mod_cast one
  have hN : (1:ℝ)≤N := by exact_mod_cast one
  have base : 2*(N:ℝ)*(n+m)+1 ≤ C*N := by dsimp [C]; push_cast; nlinarith only [hN]
  have b := pow_le_pow_left₀ (by positivity) base d
  rw [mul_pow] at b
  have count : (traceCount n m N:ℝ) ≤ 2*C^d*N^d := by
    unfold traceCount; push_cast; change 2*(2*(N:ℝ)*(n+m)+1)^d ≤ _; linarith only [b]
  have fat : (0:ℝ)<(d+1).factorial := by positivity
  have ap : 0 < a^(d+1) := by positivity
  change 2*C^d*(d+1).factorial/a^(d+1) ≤ N at second
  have hh := (div_le_iff₀ ap).mp second
  have pp := mul_le_mul_of_nonneg_right hh (by positivity : 0≤(N:ℝ)^d)
  have lower : 2*C^d*N^d ≤ (a*N)^(d+1)/(d+1).factorial := by
    rw [le_div_iff₀ fat,mul_pow,show (N:ℝ)^(d+1)=(N:ℝ)^d*N from pow_succ _ d]
    nlinarith only [pp]
  have hex := lower.trans (Real.pow_div_factorial_le_exp (a*N) (mul_nonneg ha.le rp.le) (d+1))
  refine ⟨(div_le_iff₀ (by positivity : 0<γ^2)).mp first,?_⟩
  rw [show -(N:ℝ)*γ^2/32= -(a*N) by dsimp [a]; ring,Real.exp_neg,←div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr (count.trans hex)

end

/-- A rational-arithmetic sample size: no real operations or exponential
comparison are needed to compute this conservative bound. -/
def rationalSize (n m : ℕ) (g : ℚ) : ℕ :=
  max 1 (max ⌈16/g^2⌉₊ ⌈2*(2*((n:ℚ)+m)+1)^(n*m+1) * (n*m+2).factorial / (g^2/32)^(n*m+2)⌉₊)

theorem enough_rationalSize (n m : ℕ) {g : ℚ} (hg : 0<g) :
    enough n m (rationalSize n m g) (g:ℝ) := by
  have o : 1 ≤ rationalSize n m g := le_max_left _ _
  have f : 16/g^2 ≤ (rationalSize n m g : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have s : 2*(2*((n:ℚ)+m)+1)^(n*m+1)*(n*m+2).factorial/(g^2/32)^(n*m+2) ≤ (rationalSize n m g : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right 1 _)))
  apply enough_of_factorial (by exact_mod_cast hg) o
  · exact_mod_cast f
  · push_cast
    exact_mod_cast s

/-- A computed index for simultaneous approximation of all real-board error risks. -/
theorem uniform_outputs_rational_size (n m : ℕ) {g : ℚ} (hg : 0<g) {ε : ℝ} (he : 0<ε)
    (μ : Measure (Report n m)) [IsProbabilityMeasure μ] :
    ∃ x : Fin (rationalSize n m g) → Report n m,
      ∀ A, |empirical A ε x - μ.real (errors A ε)| ≤ (g:ℝ) :=
  uniform_outputs_of_enough he (by exact_mod_cast hg) (enough_rationalSize n m hg) μ

end GameUniqueness.EquilibriumCertificates.ReportLottery
