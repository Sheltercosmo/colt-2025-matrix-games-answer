import MatrixGames.EquilibriumCertificates.PriorBellmanStability
import MatrixGames.EquilibriumCertificates.LikelihoodWeightedPriors

/-! A dimension-controlled equal-weight list in the actual finite-prior Bellman recursion. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open FiniteExperiment ReportLottery OrderedRing Finset Real
open scoped BigOperators
noncomputable section
variable {I Q Y T : Type*} [Fintype I] [Fintype Q] [Fintype Y] [Fintype T] [Nonempty Q] {n m k : ℕ}

def correct (B : Board n m) (ε : ℝ) (x : Report n m) := Good B ε x.1 x.2

private theorem weighted_miss (B : I→Board n m) (ε : ℝ) (e : I→ℝ) (x : Report n m) :
    missed (fun i => correct (B i) ε) e x=∑ i,e i*EnvironmentPrior.miss (B i) x ε := by
  classical
  unfold missed
  apply sum_congr rfl; intro i _
  by_cases h : Good (B i) ε x.1 x.2 <;> simp [correct,EnvironmentPrior.miss,h]

theorem likelihood_reindex {J : Type*} (p : I→Q→Lottery (Option Y)) (z : J→I)
    (h : ℕ) (v : Address Q Y h) (j : J) :
    likelihood (fun b => p (z b)) h v j=likelihood p h v (z j) := by
  induction h with
  | zero => rfl
  | succ h ih => cases v with
    | none => rfl
    | some v => obtain ⟨⟨q,y⟩,w⟩ := v; simp only [likelihood,ih]

/-- Any finite normalized prior on competing environments admits one equally
weighted list of length k. It works for all target priors, channels on those
targets, fallback prices and nonnegative alternative multipliers. -/
theorem bounded_environment_prior (prior : Lottery I) (B : I→Board n m)
    (p : I→Q→Lottery (Option Y)) (ε : ℝ) (H : ℕ) {a : ℝ} (ap : 0<a)
    (size : 4≤k*a^2)
    (tail : 2*(signedCount (Fintype.card (Address Q Y H)) n m k:ℝ)*exp (-(k:ℝ)*a^2/32)≤1) :
    ∃ z : Fin k→I, ∀ (o : T→Q→Lottery (Option Y)) (c : T→ℝ) (U mult : ℝ), 0≤mult →
      |boundedPriorValue (Sum.elim o p) (fun i => correct (B i) ε) U H c (fun i => mult*prior.mass i) -
       boundedPriorValue (Sum.elim o (fun j => p (z j))) (fun j => correct (B (z j)) ε) U H c (fun _ => mult/k)|≤
        Fintype.card (Address Q Y H)*(mult*a) := by
  classical
  letI : Nonempty (Address Q Y H) := ⟨root H⟩
  obtain ⟨z,zd⟩ := uniform_prior prior B ε (likelihood p H) (likelihood_bounds p H) ap size tail
  refine ⟨z,fun o c U mult lp => ?_⟩
  apply bellman_close o p (fun j => p (z j)) (fun i => correct (B i) ε) (fun j => correct (B (z j)) ε)
    U (mult*a) (mul_nonneg lp ap.le)
  intro v x
  simp only [weighted_miss,likelihood_reindex]
  let f := fun i => likelihood p H v i*EnvironmentPrior.miss (B i) x ε
  have id1 : (∑ i, (mult*prior.mass i*likelihood p H v i)*EnvironmentPrior.miss (B i) x ε) =
      mult*∑ i,prior.mass i*f i := by simp [f,mul_sum,mul_assoc]
  have id2 : (∑ j, (mult/k*likelihood p H v (z j))*EnvironmentPrior.miss (B (z j)) x ε) =
      mult*((∑ j,f (z j))/k) := by simp [f,mul_sum,sum_div,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  rw [id1,id2,←mul_sub,abs_mul,abs_of_nonneg lp,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (zd v x) lp

/-- The explicit sample condition in the manuscript implies the smaller
signed-vector count used by the quadrature proof. -/
theorem sufficient_sample (J n m k : ℕ) {a : ℝ}
    (h : 8*(J:ℝ)*(1+4*k*(n+m))^(n*m+n+m+1)*exp (-(k:ℝ)*a^2/32)<1) :
    2*(signedCount J n m k:ℝ)*exp (-(k:ℝ)*a^2/32)≤1 := by
  have b : (1:ℝ)≤(1+4*(k:ℝ)*(n+m))^(n*m+n+m+1) := one_le_pow₀ (by linarith [show (0:ℝ)≤4*(k:ℝ)*(n+m) by positivity])
  have z : (2*(k:ℝ)*(n+m)+1)^(n*m+n+m+1)≤(1+4*(k:ℝ)*(n+m))^(n*m+n+m+1) := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤_) (show (0:ℝ)≤n+m by positivity)]
  apply le_trans _ h.le
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold signedCount
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg J : (0:ℝ)≤_),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg J : (0:ℝ)≤_)]

end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
