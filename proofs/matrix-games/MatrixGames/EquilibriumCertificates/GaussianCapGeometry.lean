import MatrixGames.EquilibriumCertificates.GaussianBoardPosterior
import MatrixGames.EquilibriumCertificates.TypicalBoardStopping

/-! # Precision and time scales under a deterministic observation cap

Discard the rows with more than 256 times the average number of observations.
Each retained row then has a uniform posterior standard-deviation lower
bound. At the chosen cap its product with the Gaussian spacing scale exceeds
four times the desired accuracy. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Finset Filter
open MatrixGames.EquilibriumCertificates NormalProjection
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
variable {n : ℕ}

def retainedRows (k : Fin n×Fin n→ℕ) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => n*(∑ j,k (i,j))≤256*t

theorem retained_card (k : Fin n×Fin n→ℕ) (t : ℕ) (total : ∑ ij,k ij=t) :
    256*(univ \ retainedRows k t).card≤n := by
  classical
  let H := univ \ retainedRows k t
  have heavy (i : Fin n) (hi : i∈H) : 256*t<n*∑ j,k (i,j) := by simpa [H,retainedRows] using hi
  by_cases h : H.Nonempty
  · have lt := sum_lt_sum_of_nonempty h heavy
    have le : (∑i∈H,n * ∑ j,k (i,j))≤n*t := by
      rw [←mul_sum]
      apply Nat.mul_le_mul_left
      rw [←total,Fintype.sum_prod_type]
      exact sum_le_sum_of_subset (subset_univ H)
    have cap : H.card*(256*t)<n*t := by simpa only [sum_const,nsmul_eq_mul] using lt.trans_le le
    rw [←Nat.mul_assoc] at cap
    exact (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right cap)).trans_eq' (by rw [Nat.mul_comm 256 H.card])
  · have : H=∅ := not_nonempty_iff_eq_empty.mp h
    change 256*H.card≤n
    simp [this]

theorem row_variance_on_retained (k : Fin n×Fin n→ℕ) (t : ℕ) {v : ℝ≥0} (hv : 0<v) (q : Fin n→ℝ)
    (total : ∑j,q j=1) (i : Fin n) (hi : i∈retainedRows k t) :
    1/((n:ℝ)/v+256*t/n) ≤ (weightedVariance q (fun j => channelPosteriorVariance v (k (i,j))):ℝ) := by
  have npos : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have vp : 0<(v:ℝ) := by exact_mod_cast hv
  have count : n*(∑ j,k (i,j))≤256*t := (mem_filter.mp hi).2
  have count' : (∑ j,(k (i,j):ℝ))≤256*t/n := by
    apply (le_div_iff₀ npos).mpr
    rw [mul_comm]
    exact_mod_cast count
  have pp : 0<(n:ℝ)/v+∑ j,(k (i,j):ℝ) := by positivity
  refine (one_div_le_one_div_of_le pp (add_le_add_left count' _)).trans ?_
  simpa using posterior_precision_lower v hv (fun j => k (i,j)) q total

theorem record_count_at_cap (P : Rule n n) (A : Fin n→Fin n→ℝ) (t : ℕ) (x : Past) :
    ∑ ij, recordCount (gaussianRecord P A id t x) ij=t := by
  classical
  have sum (xs : List ((Fin n×Fin n)×ℝ)) : (∑ i,recordCount xs i)=xs.length := by
    induction xs with
    | nil => simp [recordCount]
    | cons hd xs ih =>
      obtain ⟨j,v⟩ := hd
      have eq (i : Fin n×Fin n) : recordCount ((j,v)::xs) i=recordCount xs i+if i=j then 1 else 0 := by
        by_cases h : i=j
        · subst i; simp [recordCount]
        · simp [recordCount,h,Ne.symm]
      simp only [eq,sum_add_distrib,ih]; simp
  have len (s : ℕ) (h : Past) : (gaussianRecord P A id s h).length=s := by
    induction s generalizing h with
    | zero => rfl
    | succ s ih => exact congrArg Nat.succ (ih _)
  exact (sum _).trans (len _ _)

def gaussianBudget (n : ℕ) (η ε : ℝ) := (n:ℝ)*η^2*log n/ε^2

def gaussianCap (n : ℕ) (η ε : ℝ) := ⌊gaussianBudget n η ε/134217728⌋₊

def minSigma (n : ℕ) (v : ℝ≥0) (t : ℕ) := sqrt (1/((n:ℝ)/v+256*t/n))

/-- Elementary finite calibration, before taking a limit in the dimension. -/
theorem cap_separation {η ε : ℝ} {v : ℝ≥0} (ηp : 0<η) (ep : 0<ε) (vp : 0<v) (hn : 1<n)
    (acc : (n:ℝ)*ε^2 ≤ η^2*(v:ℝ)*log n/16384) :
    4*ε < η*minSigma n v (gaussianCap n η ε)*(sqrt (log n)/8) := by
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ln := log_pos (by exact_mod_cast hn : 1<(n:ℝ))
  have vr : 0<(v:ℝ) := by exact_mod_cast vp
  let t := gaussianCap n η ε
  have tp : (t:ℝ)≤gaussianBudget n η ε/134217728 := Nat.floor_le (by unfold gaussianBudget; positivity)
  have total_pos : 0 < (n:ℝ)/v + 256*t/n := by positivity
  have first : ε^2*((n:ℝ)/v) ≤ η^2*log n/16384 := by
    rw [←mul_div_assoc,div_le_iff₀ vr]; nlinarith only [acc]
  have second : ε^2*(256*t/n) ≤ η^2*log n/524288 := by
    rw [←mul_div_assoc,div_le_iff₀ np]
    dsimp [gaussianBudget] at tp
    rw [div_div,(le_div_iff₀ (by positivity : 0< ε^2*134217728))] at tp
    nlinarith only [tp]
  have bound : 1024*ε^2*((n:ℝ)/v+256*t/n)<η^2*log n := by
    nlinarith only [first,second,mul_pos (sq_pos_of_pos ηp) ln]
  have square : (4*ε)^2 < (η*minSigma n v t*(sqrt (log n)/8))^2 := by
    unfold minSigma
    simp only [mul_pow,div_pow,sq_sqrt ln.le,sq_sqrt (by positivity : 0≤1/((n:ℝ)/v+256*t/n))]
    rw [mul_one_div,div_mul_eq_mul_div,lt_div_iff₀ total_pos]
    nlinarith only [bound]
  apply lt_of_pow_lt_pow_left₀ 2 (by unfold minSigma; positivity) square

/-- Any accuracy that is little-o of the inverse square root of dimension
eventually satisfies the finite precision condition, and the capped sampling
horizon is at least a fixed fraction of the target budget. -/
theorem eventual_cap_conditions (η : ℝ) (ηp : 0<η) (v : ℝ≥0) (vp : 0<v) (ε : ℕ→ℝ)
    (ep : ∀ n,0<ε n) (rate : Tendsto (fun n : ℕ => ε n*sqrt n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 1<n ∧
      (n:ℝ)*(ε n)^2 ≤ η^2*(v:ℝ)*log n/16384 ∧
      gaussianBudget n η (ε n)/536870912 ≤ (gaussianCap n η (ε n):ℝ)/2 := by
  have vr : 0<(v:ℝ) := by exact_mod_cast vp
  have ns : Tendsto (fun n : ℕ => (ε n*sqrt n)^2) atTop (𝓝 0) := by simpa using rate.pow 2
  have lg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ns.eventually_lt_const (by positivity : 0<η^2*(v:ℝ)/16384),
    ns.eventually_lt_const (show (0:ℝ)<1 by norm_num), lg.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (268435456/η^2),
    eventually_ge_atTop (2:ℕ)] with n small tiny logbig large two
  have nsq : (ε n*sqrt n)^2=(ε n)^2*n := by rw [mul_pow,sq_sqrt (Nat.cast_nonneg n)]
  rw [nsq] at small tiny
  have np : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have en := ep n
  have es : (ε n)^2≤1 := by nlinarith only [tiny,mul_nonneg (sq_nonneg (ε n)) (sub_nonneg.mpr np)]
  have pre : 268435456 ≤ (n:ℝ)*η^2 := (div_le_iff₀ (sq_pos_of_pos ηp)).mp large
  have budget : 268435456 ≤ gaussianBudget n η (ε n) := by
    unfold gaussianBudget
    apply (le_div_iff₀ (sq_pos_of_pos en)).mpr
    nlinarith only [es,pre,mul_nonneg (mul_nonneg (le_trans zero_le_one np) (sq_nonneg η))
      (sub_nonneg.mpr logbig)]
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [small,mul_nonneg (mul_nonneg (sq_nonneg η) vr.le) (sub_nonneg.mpr logbig)]
  · have h := Nat.lt_floor_add_one (gaussianBudget n η (ε n)/134217728)
    change _ ≤ (⌊gaussianBudget n η (ε n)/134217728⌋₊:ℝ)/2
    linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
