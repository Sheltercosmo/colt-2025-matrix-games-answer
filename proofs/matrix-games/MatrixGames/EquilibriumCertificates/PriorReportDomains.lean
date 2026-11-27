import MatrixGames.EquilibriumCertificates.BoundedEnvironmentPrior

/-! The equal-weight compression theorem on a specified report domain, including the compact game simplexes. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open FiniteExperiment ReportLottery OrderedRing Finset Real
open scoped BigOperators
noncomputable section
variable {I Q Y T : Type*} [Fintype I] [Fintype Q] [Fintype Y] [Fintype T] [Nonempty Q] {n m k : ℕ}
private theorem readout_miss {O : Type*} (f : O→Report n m) (B : I→Board n m) (ε : ℝ) (e : I→ℝ) (x : O) :
    missed (fun i x => correct (B i) ε (f x)) e x=∑ i,e i*EnvironmentPrior.miss (B i) (f x) ε := by
  classical
  unfold missed
  apply sum_congr rfl; intro i _
  by_cases h : Good (B i) ε (f x).1 (f x).2 <;> simp [correct,EnvironmentPrior.miss,h]

/-- Any finite normalized prior on competing environments admits one equally
weighted list of length k. It works for all target priors, channels on those
targets, fallback prices and nonnegative alternative multipliers. -/
theorem compress_readout {O : Type*} [Nonempty O] (readout : O→Report n m) (prior : Lottery I) (B : I→Board n m)
    (p : I→Q→Lottery (Option Y)) (ε : ℝ) (H : ℕ) {a : ℝ} (ap : 0<a)
    (size : 4≤k*a^2)
    (tail : 2*(signedCount (Fintype.card (Address Q Y H)) n m k:ℝ)*exp (-(k:ℝ)*a^2/32)≤1) :
    ∃ z : Fin k→I, ∀ (o : T→Q→Lottery (Option Y)) (c : T→ℝ) (U mult : ℝ), 0≤mult →
      |boundedPriorValue (Sum.elim o p) (fun i x => correct (B i) ε (readout x)) U H c (fun i => mult*prior.mass i) -
       boundedPriorValue (Sum.elim o (fun j => p (z j))) (fun j x => correct (B (z j)) ε (readout x)) U H c (fun _ => mult/k)|≤
        Fintype.card (Address Q Y H)*(mult*a) := by
  classical
  letI : Nonempty (Address Q Y H) := ⟨root H⟩
  obtain ⟨z,zd⟩ := uniform_prior prior B ε (likelihood p H) (likelihood_bounds p H) ap size tail
  refine ⟨z,fun o c U mult lp => ?_⟩
  apply bellman_close o p (fun j => p (z j)) (fun i x => correct (B i) ε (readout x)) (fun j x => correct (B (z j)) ε (readout x))
    U (mult*a) (mul_nonneg lp ap.le)
  intro v x
  simp only [readout_miss,likelihood_reindex]
  let f := fun i => likelihood p H v i*EnvironmentPrior.miss (B i) (readout x) ε
  have id1 : (∑ i, (mult*prior.mass i*likelihood p H v i)*EnvironmentPrior.miss (B i) (readout x) ε) =
      mult*∑ i,prior.mass i*f i := by simp [f,mul_sum,mul_assoc]
  have id2 : (∑ j, (mult/k*likelihood p H v (z j))*EnvironmentPrior.miss (B (z j)) (readout x) ε) =
      mult*((∑ j,f (z j))/k) := by simp [f,mul_sum,sum_div,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  rw [id1,id2,←mul_sub,abs_mul,abs_of_nonneg lp,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (zd v (readout x)) lp


end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
