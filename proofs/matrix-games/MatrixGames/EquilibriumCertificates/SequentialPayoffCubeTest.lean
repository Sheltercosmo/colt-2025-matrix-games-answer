import MatrixGames.EquilibriumCertificates.CyclicPayoffSampling

/-! # A sequential test for membership in a payoff cube

Every complete batch reuses the observations already made. A geometric tail
controls false acceptance over infinitely many inspections and the expected
number of inspections at the named matrix.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.CubeTest
open Real MeasureTheory Set CommonAnswer
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {r : ℝ} {c : ℝ≥0}

def batch (n m : ℕ) (r : ℝ) (c : ℝ≥0) := ⌈8*(c:ℝ)*log (32*(n:ℝ)*m)/r^2⌉₊

theorem batch_pos (hr : 0<r) (hc : 0<c) : 0<batch n m r c := by
  apply Nat.ceil_pos.mpr
  have hn : 1≤(n:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤n)
  have hm : 1≤(m:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤m)
  have lp : 0<log (32*(n:ℝ)*m) := log_pos (by nlinarith [mul_le_mul hn hm zero_le_one (Nat.cast_nonneg n)])
  positivity

def epoch (n m k l : ℕ) := n*m*(k*(l+1))

def partialRule (A : Fin n→Fin m→ℝ) (r : ℝ) (k : ℕ) (x : Answer n m) : Rule n m := by
  classical
  let U (t : ℕ) := {h : Past | ∃ l, t=epoch n m k l ∧ cube A (r/2) (Cyclic.estimate (k*(l+1)) h)}
  have meas (t : ℕ) : MeasurableSet (U t) := by
    simp only [U,Set.setOf_exists,Set.setOf_and,cube,Set.setOf_forall]
    apply MeasurableSet.iUnion; intro l
    apply MeasurableSet.inter (MeasurableSet.const _)
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    exact measurableSet_le ((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (Cyclic.estimate_measurable _))).sub_const _).abs) measurable_const
  exact {
    cell := fun t _ => Cyclic.visits t
    halt := fun t h => decide (h∈U t)
    advice := fun _ _ => x
    cell_m := fun _ => measurable_const
    halt_m := fun t => by
      apply measurable_to_countable'; intro b; cases b
      · simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_false_iff_not]; exact (meas t).compl
      · simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq]; exact meas t
    advice_m := fun _ => measurable_const }

theorem stop_iff (A : Fin n→Fin m→ℝ) (r : ℝ) (k : ℕ) (x : Answer n m) (t : ℕ) (ω : Tape n m) :
    stops (partialRule A r k x) t ω ↔ ∃ l, t=epoch n m k l ∧
      cube A (r/2) (Cyclic.estimate (k*(l+1)) (atStage (partialRule A r k x) ω t)) := by
  classical
  simp only [stops,partialRule,decide_eq_true_eq,Set.mem_setOf_eq]

def bad (P : Rule n m) (B : Fin n→Fin m→ℝ) (r : ℝ) (k l : ℕ) : Set (Tape n m) :=
  {ω | ¬cube B (r/2) (Cyclic.estimate (k*(l+1)) (atStage P ω (epoch n m k l)))}

theorem bad_tail (A B : Fin n→Fin m→ℝ) (x : Answer n m) (hr : 0<r) (hc : 0<c) (E : CellLaws B c) (l : ℕ) :
    let k := batch n m r c
    law E (bad (partialRule A r k x) B r k l) ≤ ENNReal.ofReal ((1/8:ℝ)^(l+1)) := by
  let k := batch n m r c
  have hp := batch_pos (n:=n) (m:=m) hr hc
  have t := Cyclic.cube_error (partialRule A r k x) (fun _ _ => rfl) E hc
    (k:=k*(l+1)) (Nat.mul_pos hp (Nat.succ_pos _)) (show 0≤r/2 by positivity)
  have cc : 0<(c:ℝ) := by exact_mod_cast hc
  have nm : 1≤(n:ℝ)*m := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (NeZero.one_le : 1≤n)) (by exact_mod_cast (NeZero.one_le : 1≤m))
  have km := Nat.le_ceil (8*(c:ℝ)*log (32*(n:ℝ)*m)/r^2)
  change _≤(k:ℝ) at km
  rw [div_le_iff₀ (sq_pos_of_pos hr)] at km
  let z := exp (-(k:ℝ)*(r/2)^2/(2*c))
  have zpos : 0<z := exp_pos _
  have small : 2*((n:ℝ)*m)*z ≤ 1/8 := by
    have lo : -(k:ℝ)*(r/2)^2/(2*c)≤ -log (32*(n:ℝ)*m) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [km]
    have h := exp_le_exp.mpr lo
    have pos : 0<32*(n:ℝ)*m := by nlinarith only [nm]
    rw [exp_neg,exp_log pos] at h
    have mult := mul_le_mul_of_nonneg_left h (by positivity : 0≤2*((n:ℝ)*m))
    refine mult.trans ?_
    rw [←div_eq_mul_inv,div_le_iff₀ pos]; nlinarith only [nm]
  have exp_id : exp (-(↑(k*(l+1):ℕ):ℝ)*(r/2)^2/(2*c)) = z^(l+1) := by
    rw [←exp_nat_mul]; congr 1; push_cast; ring
  rw [exp_id] at t
  have scale : 2*((n:ℝ)*m)≤(2*((n:ℝ)*m))^(l+1) :=
    (by rw [pow_succ]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
  have out := (mul_le_mul_of_nonneg_right scale (pow_nonneg zpos.le (l+1))).trans
    ((mul_pow _ _ _).ge.trans (pow_le_pow_left₀ (by positivity) small _))
  have bd := ENNReal.ofReal_le_ofReal (t.trans (by nlinarith only [out] : _≤(1/8:ℝ)^(l+1)))
  simpa only [bad,epoch,k,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using bd

private theorem sum_tail : (∑' l : ℕ, ENNReal.ofReal ((1/8:ℝ)^(l+1))) ≤ ENNReal.ofReal (1/4) := by
  simp_rw [pow_succ,mul_comm _ (1/8:ℝ)]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one (by norm_num : 0≤(1/8:ℝ)) (by norm_num)).mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem outside_error (A : Fin n→Fin m→ℝ) {B : Fin n→Fin m→ℝ} (x : Answer n m) (hr : 0<r) (hc : 0<c)
    (E : CellLaws B c) (outside : ¬cube A r B) (ε : ℝ) :
    let k := batch n m r c
    law E (error (partialRule A r k x) B ε) ≤ ENNReal.ofReal (1/4) := by
  let k := batch n m r c
  let P := partialRule A r k x
  have inc : error P B ε ⊆ ⋃ l, bad P B r k l := by
    rintro ω ⟨t,st,_⟩
    obtain ⟨l,et,inside⟩ := (stop_iff A r k x t ω).mp st.1
    refine Set.mem_iUnion.mpr ⟨l,?_⟩
    intro trueMean
    apply outside
    intro i j
    subst t
    have a := inside i j; have b := trueMean i j
    linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2,
      abs_sub_le (B i j) (Cyclic.estimate (k*(l+1)) (atStage P ω (epoch n m k l)) i j) (A i j),
      abs_sub_comm (B i j) (Cyclic.estimate (k*(l+1)) (atStage P ω (epoch n m k l)) i j)]
  exact (measure_mono inc).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (fun l => bad_tail A B x hr hc E l)).trans sum_tail))


/-- The center cost is finite even when the test runs without a deadline. -/
theorem center_expected (A : Fin n→Fin m→ℝ) (x : Answer n m) (hr : 0<r) (hc : 0<c)
    (E : CellLaws A c) :
    let k := batch n m r c
    expected (partialRule A r k x) E ≤ 2*(n*m*k:ℕ) := by
  classical
  let k := batch n m r c
  let P := partialRule A r k x
  let H := n*m*k
  have hp : 0<H := Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) (batch_pos hr hc)
  letI : NeZero H := ⟨hp.ne'⟩
  let survives (t : ℕ) := {ω | ∀ j : Fin (t+1), ¬stops P j ω}
  have ms (t : ℕ) : MeasurableSet (survives t) := by
    simp only [survives,Set.setOf_forall]; exact MeasurableSet.iInter fun j => (stops_measurable P j).compl
  have cost : expected P E = ∑' t, law E (survives t) := by
    change (∫⁻ ω, ∑' t, (if ω∈survives t then (1:ℝ≥0∞) else 0) ∂law E)=_
    have ind (t : ℕ) (ω : Tape n m) : (if ω∈survives t then (1:ℝ≥0∞) else 0) =
        (survives t).indicator (fun _ => (1:ℝ≥0∞)) ω := by classical simp [Set.indicator]
    simp_rw [ind]
    rw [lintegral_tsum (fun t => (measurable_const.indicator (ms t)).aemeasurable)]
    simp [lintegral_indicator,ms]
  have each (u : ℕ) (i : Fin H) : law E (survives ((Nat.divModEquiv H).symm (u,i))) ≤
      ENNReal.ofReal ((1/8:ℝ)^u) := by
    cases u with
    | zero => simpa using (prob_le_one : law E (survives ((Nat.divModEquiv H).symm (0,i)))≤1)
    | succ l =>
      refine (measure_mono ?_).trans (bad_tail A A x hr hc E l)
      intro ω live inside
      have tbound : epoch n m k l ≤ (Nat.divModEquiv H).symm (l+1,i) := by
        change n*m*(k*(l+1)) ≤ _
        simp only [Nat.divModEquiv,Equiv.coe_fn_symm_mk]
        dsimp [H]; rw [←Nat.mul_assoc,Nat.mul_comm (n*m*k) (l+1)]; omega
      exact live ⟨_,Nat.lt_succ_of_le tbound⟩ ((stop_iff A r k x _ ω).mpr ⟨l,rfl,inside⟩)
  change expected P E≤2*(H:ℝ≥0∞)
  rw [cost,←(Nat.divModEquiv H).symm.tsum_eq (fun t => law E (survives t)),ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum (g:=fun u => ∑' _ : Fin H, ENNReal.ofReal ((1/8:ℝ)^u))
    (fun u => ENNReal.tsum_le_tsum (each u))).trans ?_
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.tsum_mul_left]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_of_lt_one
    (by norm_num : 0≤(1/8:ℝ)) (by norm_num)),tsum_geometric_of_lt_one (by norm_num) (by norm_num),mul_comm]
  apply mul_le_mul_right'; norm_num

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.CubeTest

