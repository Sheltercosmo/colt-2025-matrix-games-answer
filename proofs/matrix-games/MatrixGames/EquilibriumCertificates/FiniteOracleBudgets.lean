import MatrixGames.EquilibriumCertificates.BoundedHorizonApproximation
import Mathlib.Data.Rat.Floor

/-! # Explicit rational resolution and sampling budgets

All natural counts and rational safety margins are computable from dimensions,
precision, proxy scale, confidence, and requested additive accuracy. A linear
upper bound on the logarithm suffices for the auxiliary sampling budgets.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.OracleBudget
open Real BlockContrast
open scoped NNReal ENNReal

def reps (n m : ℕ) (η ε β : ℚ) := ⌈(8*η^2*(2*n*m/β))/ε^2⌉₊+1
def sweepCost (n m : ℕ) (η ε β : ℚ) := sweepLength n m (reps n m η ε β)
def margin (δ e : ℚ) (U₀ : ℕ) := min (δ/32) (e*δ/(32*(U₀+1)))
def capRatio (e : ℚ) (U₀ : ℕ) := e/(U₀+1)
def deadline (U : ℕ) (q : ℚ) := ⌈(U:ℚ)/q⌉₊+1
def resolution (β e : ℚ) (C : ℕ) := min β (e/(C+1))
def smoothWidth (η tol : ℚ) (K : ℕ) := min (η/2) (η*tol/(2*(K+1)))
def binWidth (r tol : ℚ) (K : ℕ) := r*tol/(4*(K+1))
def noiseTolerance (r tol : ℚ) (K : ℕ) := r*tol/(K+1)
def radiusBins (η r h e : ℚ) (U K : ℕ) :=
  ⌈(1+4*((U:ℚ)+1)*(K+1)*(η^2+r^2)/e)/h⌉₊+1

theorem reps_spec (n m : ℕ) {η ε β : ℚ} (ep : 0<ε) (bp : 0<β) :
    0<reps n m η ε β ∧ 8*(η:ℝ)^2*log (2*n*m/(β:ℝ)) ≤ (reps n m η ε β:ℝ)*(ε:ℝ)^2 := by
  refine ⟨Nat.succ_pos _,?_⟩
  have bp' : (0:ℝ)<β := by exact_mod_cast bp
  have ep' : (0:ℝ)<ε := by exact_mod_cast ep
  have k : (8*η^2*(2*n*m/β))/ε^2 ≤ (reps n m η ε β:ℚ) :=
    (Nat.le_ceil _).trans (by unfold reps; push_cast; linarith)
  have k' : (8*(η:ℝ)^2*(2*n*m/(β:ℝ)))/(ε:ℝ)^2 ≤ (reps n m η ε β:ℝ) := by exact_mod_cast k
  have base : log (2*n*m/(β:ℝ)) ≤ 2*n*m/(β:ℝ) := by
    by_cases hp : 0<2*(n:ℝ)*m/(β:ℝ)
    · linarith [Real.log_le_sub_one_of_pos hp]
    · have z : 2*(n:ℝ)*m/(β:ℝ)=0 := le_antisymm (le_of_not_gt hp) (by positivity)
      simp [z]
  exact (mul_le_mul_of_nonneg_left base (by positivity)).trans ((div_le_iff₀ (sq_pos_of_pos ep')).mp k')

theorem margin_spec {δ e : ℚ} (dp : 0<δ) (ep : 0<e) (U₀ : ℕ) :
    0<margin δ e U₀ ∧ 10*margin δ e U₀*U₀/δ ≤ e := by
  let γ := margin δ e U₀
  have pos : 0<γ := lt_min (by positivity) (by positivity)
  have h : γ ≤ e*δ/(32*((U₀:ℚ)+1)) := min_le_right ..
  have u : 0<32*((U₀:ℚ)+1) := by positivity
  have a := (le_div_iff₀ u).mp h
  exact ⟨pos,(div_le_iff₀ dp).mpr (by nlinarith [mul_nonneg pos.le (Nat.cast_nonneg U₀ : (0:ℚ)≤_)])⟩

theorem cap_spec {e : ℚ} (ep : 0<e) (U₀ U : ℕ) :
    let q := capRatio e U₀
    0<q ∧ q*U₀≤e ∧ (U:ℚ)≤q*deadline U q := by
  let q := capRatio e U₀
  have qp : 0<q := by dsimp [q,capRatio]; positivity
  have u : (U:ℚ)/q≤(deadline U q:ℚ) := (Nat.le_ceil _).trans (by unfold deadline; push_cast; linarith)
  have qe : q*((U₀:ℚ)+1)=e := by dsimp [q,capRatio]; field_simp
  exact ⟨qp,by linarith,by simpa [mul_comm] using (div_le_iff₀ qp).mp u⟩

theorem resolution_spec {e β : ℚ} (ep : 0<e) (bp : 0<β) (C : ℕ) :
    let s := resolution β e C
    0<s ∧ s≤β ∧ C*s≤e := by
  let s := resolution β e C
  have sp : 0<s := lt_min bp (by positivity)
  have u : s*((C:ℚ)+1)≤e := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  exact ⟨sp,min_le_left ..,by linarith⟩

theorem mesh_spec {η tol : ℚ} (yp : 0<η) (lp : 0<tol) (K : ℕ) :
    let r := smoothWidth η tol K
    let h := binWidth r tol K
    let ξ := noiseTolerance r tol K
    0<r ∧ r<η ∧ 0<h ∧ 0<ξ ∧ K*(h/r+r/(2*η))≤tol ∧ K*(ξ/(2*r))≤tol := by
  let r := smoothWidth η tol K
  have rp : 0<r := lt_min (by positivity) (by positivity)
  have ratio : r≤η*tol/(2*((K:ℚ)+1)) := min_le_right ..
  have ke : (0:ℚ)<K+1 := by positivity
  have ch : binWidth r tol K/r = tol/(4*((K:ℚ)+1)) := by unfold binWidth; field_simp; ring
  have nx : noiseTolerance r tol K/(2*r)=tol/(2*((K:ℚ)+1)) := by unfold noiseTolerance; field_simp; ring
  have rd : r/(2*η)≤tol/(4*((K:ℚ)+1)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [(le_div_iff₀ (by positivity : 0<2*((K:ℚ)+1))).mp ratio]
  have common : (K:ℚ)*(tol/(2*((K:ℚ)+1)))≤tol := by
    rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg K : (0:ℚ)≤_) lp.le]
  refine ⟨rp,(min_le_left ..).trans_lt (half_lt_self yp),by dsimp [binWidth]; positivity,
    by dsimp [noiseTolerance]; positivity,?_,?_⟩
  · rw [ch]
    refine (mul_le_mul_of_nonneg_left (add_le_add_left rd _) (Nat.cast_nonneg K)).trans ?_
    convert common using 2; field_simp; ring
  · rwa [nx]

theorem window_spec {η r h e : ℚ} (ep : 0<e) (hp : 0<h) (yp : 0<η) (U K : ℕ) :
    (U:ℝ)*K*(2*exp (-((radiusBins η r h e U K:ℝ)*(h:ℝ))^2/(2*((η:ℝ)^2+(r:ℝ)^2)))) ≤ (e:ℝ) := by
  let J := radiusBins η r h e U K
  have b : (1+4*((U:ℚ)+1)*(K+1)*(η^2+r^2)/e)/h ≤ (J:ℚ) :=
    (Nat.le_ceil _).trans (by dsimp [J,radiusBins]; push_cast; linarith)
  have j := (div_le_iff₀ hp).mp b
  have y : 0 < η^2+r^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos yp) (sq_nonneg _)
  have one : (1:ℚ)≤J*h := by linarith [show 0≤4*((U:ℚ)+1)*(K+1)*(η^2+r^2)/e by positivity]
  have sq : 4*(U:ℚ)*K*(η^2+r^2) ≤ (J*h)^2*e := by
    have h1 : 4*((U:ℚ)+1)*(K+1)*(η^2+r^2)≤(J*h)*e := (div_le_iff₀ ep).mp (by linarith)
    have h2 : (J*h)≤(J*h)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0≤(J:ℚ)*h by positivity)]
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_right h2 ep.le))
    gcongr <;> linarith
  have sq' : 4*(U:ℝ)*K*((η:ℝ)^2+(r:ℝ)^2)≤((J:ℝ)*(h:ℝ))^2*(e:ℝ) := by exact_mod_cast sq
  have y' : (0:ℝ)<(η:ℝ)^2+(r:ℝ)^2 := by exact_mod_cast y
  have ep' : (0:ℝ)<e := by exact_mod_cast ep
  let v : ℝ := ((J:ℝ)*(h:ℝ))^2/(2*((η:ℝ)^2+(r:ℝ)^2))
  have z : 2*(U:ℝ)*K≤v*(e:ℝ) := by dsimp [v]; rw [div_mul_eq_mul_div]; apply (le_div_iff₀ (by positivity)).mpr; linarith
  have ee : v≤exp v := by linarith [add_one_le_exp v]
  change _*(2*exp (_))≤_
  rw [show -((radiusBins η r h e U K:ℝ)*(h:ℝ))^2/(2*((η:ℝ)^2+(r:ℝ)^2)) = -v by dsimp [v,J]; ring,exp_neg]
  calc (U:ℝ)*K*(2*(exp v)⁻¹) = (2*U*K)/(exp v) := by ring
       _ ≤ _ := (div_le_iff₀ (exp_pos v)).mpr (by nlinarith [mul_le_mul_of_nonneg_right ee ep'.le])

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.OracleBudget
