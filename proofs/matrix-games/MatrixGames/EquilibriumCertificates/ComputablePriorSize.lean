import MatrixGames.EquilibriumCertificates.LikelihoodWeightedPriors

/-! A rational-only sample-size rule for likelihood-weighted alternative priors. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open ReportLottery Real
variable {J n m k : ℕ}

/-- Reuse the factorial growth bound on a larger integer exponent to absorb
both the history union bound and the extra affine coordinates. -/
def priorDimension (J n m : ℕ) := n*m+n+m+1+4*J+1
def priorSize (J n m : ℕ) (a : ℚ) := rationalSize (priorDimension J n m) 1 a

private theorem domination (kp : 1≤k) :
    2*signedCount J n m k ≤ traceCount (priorDimension J n m) 1 k := by
  let d := n*m+n+m+1
  let M := priorDimension J n m
  let A := 2*k*(n+m)+1
  let B := 2*k*(M+1)+1
  have small : n+m≤M+1 := by dsimp [M,priorDimension]; omega
  have ab : A≤B := Nat.add_le_add_right (Nat.mul_le_mul_left (2*k) small) 1
  have base : 4*J≤B := by
    have q : 1≤2*k := by omega
    have prod := Nat.mul_le_mul_right (M+1) q
    dsimp [B,M,priorDimension] at *; omega
  have one : 1≤A^d := Nat.pow_pos (Nat.succ_pos _)
  have AtoB : A^d≤B^d := Nat.pow_le_pow_left ab d
  have deg : d+1≤M*1+1 := by dsimp [d,M,priorDimension]; omega
  have pow := Nat.pow_le_pow_right (show 0<B by dsimp [B]; omega) deg
  change 2*(2*J*(A^d+1))≤2*B^(M*1+1)
  apply le_trans _ (Nat.mul_le_mul_left 2 pow)
  rw [pow_succ B d]
  have z := Nat.mul_le_mul AtoB base
  nlinarith only [z,Nat.mul_le_mul_left J one]

theorem prior_size_certified (J n m : ℕ) {a : ℚ} (ap : 0<a) :
    let k := priorSize J n m a
    0<k ∧ 4≤(k:ℝ)*(a:ℝ)^2 ∧ 2*(signedCount J n m k:ℝ)*exp (-(k:ℝ)*(a:ℝ)^2/32)≤1 := by
  let k := priorSize J n m a
  have o : 1≤k := le_max_left _ _
  have e := enough_rationalSize (priorDimension J n m) 1 ap
  change 16≤(k:ℝ)*(a:ℝ)^2 ∧ _ at e
  have h : 2*(signedCount J n m k:ℝ)≤(traceCount (priorDimension J n m) 1 k:ℝ) := by exact_mod_cast domination o
  exact ⟨o,(by norm_num : (4:ℝ)≤16).trans e.1,(mul_le_mul_of_nonneg_right h (exp_pos _).le).trans e.2⟩

end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
