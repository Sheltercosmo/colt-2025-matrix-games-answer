import MatrixGames.EquilibriumCertificates.LatticeNetLearner
import MatrixGames.EquilibriumCertificates.LatticeOperationalForward

/-! # A common resolution for both directions of the lattice approximation -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory BlockContrast FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {η : ℚ} {ε δ γ : ℝ}

/-- Numerical choices at one competition level. They depend on the public
accuracy, confidence, and dimensions, independently of every learner and board. -/
structure LatticeParameters where
  resolution : ℚ
  resolution_pos : 0<resolution
  width : ℝ
  width_pos : 0<width
  radius : ℝ
  radius_pos : 0<radius
  horizon : ℕ

def LatticeParameters.game (p : LatticeParameters) {η : ℚ} (ep : 0<η) :=
  levelGame (n:=n) (m:=m) ep p.resolution_pos (fun _ => 0) p.width_pos p.radius_pos

def LatticeParameters.budget (p : LatticeParameters) (ep : 0<η) (ε δ γ v : ℝ) : Prop :=
  feasible (fun i => (p.game (n:=n) (m:=m) ep i).experiment ε)
    (fun i => (pointwise i.1 (sqNN (η:ℝ)) ε δ).toReal) p.horizon v (δ+2*γ)

structure FitsLevel (n m : ℕ) (η : ℚ) (ε δ γ : ℝ) (p : LatticeParameters) where
  cutoff : ℕ
  repeats : ℕ
  repeats_pos : 0<repeats
  radius_lt : p.radius<(η:ℝ)
  room : cutoff+sweepLength n m repeats<p.horizon
  sweep : 8*(η:ℝ)^2*Real.log (2*n*m/γ) ≤ (repeats:ℝ)*ε^2
  fallback : (sweepLength n m repeats:ℝ≥0∞)≤ENNReal.ofReal γ*cutoff
  horizon_fee : (sweepLength n m repeats:ℝ≥0∞)/p.horizon≤ENNReal.ofReal γ
  forward_risk : (p.horizon*n*m:ℕ)*(ENNReal.ofReal (p.width/p.radius)+ENNReal.ofReal (p.radius/(2*(η:ℝ))))≤ENNReal.ofReal γ
  forward_cost : p.horizon*((p.horizon*n*m:ℕ)*(ENNReal.ofReal (p.width/p.radius)+ENNReal.ofReal (p.radius/(2*(η:ℝ)))))≤ENNReal.ofReal (γ*(1-δ))
  reverse_risk : Fintype.card (Slots n m p.horizon)*ENNReal.ofReal ((p.resolution:ℝ)/(2*p.radius))≤ENNReal.ofReal γ
  reverse_cost : p.horizon*(Fintype.card (Slots n m p.horizon)*ENNReal.ofReal ((p.resolution:ℝ)/(2*p.radius)))≤ENNReal.ofReal (γ*(1-δ))

theorem exists_fitting_level (ep : 0<η) (he : 0<ε) (hd : 0≤δ) (hd' : δ<1) (gp : 0<γ) :
    ∃ p : LatticeParameters, Nonempty (FitsLevel n m η ε δ γ p) := by
  have ep' : 0<(η:ℝ) := by exact_mod_cast ep
  let budget := 8*(η:ℝ)^2*Real.log (2*n*m/γ)
  obtain ⟨k₀,hk⟩ := exists_nat_ge (budget/ε^2)
  let k := k₀+1
  have kp : 0<k := Nat.succ_pos _
  have repeats : budget≤(k:ℝ)*ε^2 := ((div_le_iff₀ (sq_pos_of_pos he)).mp hk).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k₀) (sq_nonneg _))
  let U := sweepLength n m k
  obtain ⟨N,hN⟩ := exists_nat_ge ((U:ℝ)/γ)
  have Ufee : (U:ℝ)≤γ*N := by simpa [mul_comm] using (div_le_iff₀ gp).mp hN
  let H := N+U+1
  have room : N+U<H := Nat.lt_succ_self _
  have Hpos : 0<H := Nat.succ_pos _
  let K := H*n*m
  have Kpos : 0<K := Nat.mul_pos (Nat.mul_pos Hpos (NeZero.pos n)) (NeZero.pos m)
  have hrH : 0<(H:ℝ) := by exact_mod_cast Hpos
  have hrK : 0<(K:ℝ) := by exact_mod_cast Kpos
  let a := γ*(1-δ)
  have ap : 0<a := mul_pos gp (sub_pos.mpr hd')
  let s := min 1 (a/(H*K))
  have sp : 0<s := lt_min zero_lt_one (div_pos ap (mul_pos hrH hrK))
  have s1 : s≤1 := min_le_left .. 
  have size : s*((H:ℝ)*K)≤a := (le_div_iff₀ (mul_pos hrH hrK)).mp (min_le_right ..)
  let r := (η:ℝ)*s/2
  have rp : 0<r := by dsimp [r]; positivity
  have rs : r<(η:ℝ) := by dsimp [r];nlinarith [mul_le_mul_of_nonneg_left s1 ep'.le]
  let h := r*s/2
  have hp : 0<h := by dsimp [h]; positivity
  obtain ⟨ξ,xp,xlt⟩ := exists_pos_rat_lt (mul_pos rp sp)
  let p : LatticeParameters := ⟨ξ,xp,h,hp,r,rp,H⟩
  have step : h/r+r/(2*(η:ℝ))≤s := by
    have a₁ : h/r=s/2 := (div_eq_iff rp.ne').mpr (by unfold h; ring)
    have a₂ : r/(2*(η:ℝ))=s/4 := (div_eq_iff (by positivity)).mpr (by unfold r;ring)
    rw [a₁,a₂];linarith
  have noise : (ξ:ℝ)/(2*r)≤s := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_pos rp sp])
  have raw (b : ℝ) (b0 : 0≤b) (bs : b≤s) : (K:ℝ)*b≤γ ∧ (H:ℝ)*(K*b)≤a := by
    have cost : (H:ℝ)*(K*b)≤a := by
      calc _ = b*((H:ℝ)*K) := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_right bs (by positivity)).trans size
    have Hge : 1≤(H:ℝ) := by exact_mod_cast Hpos
    have age : a≤γ := by dsimp [a]; nlinarith [mul_nonneg gp.le hd]
    exact ⟨(le_mul_of_one_le_left (mul_nonneg hrK.le b0) Hge).trans (cost.trans age),cost⟩
  have f := raw _ (add_nonneg (div_nonneg hp.le rp.le) (by positivity)) step
  have xp' : 0<(ξ:ℝ) := by exact_mod_cast xp
  have v := raw _ (div_nonneg xp'.le (by positivity)) noise
  have lift (b : ℝ) (b0 : 0≤b) (fb : (K:ℝ)*b≤γ) (fc : (H:ℝ)*(K*b)≤a) :
      (K:ℝ≥0∞)*ENNReal.ofReal b≤ENNReal.ofReal γ ∧ (H:ℝ≥0∞)*((K:ℝ≥0∞)*ENNReal.ofReal b)≤ENNReal.ofReal a := by
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
      (And.intro (ENNReal.ofReal_le_ofReal fb) (ENNReal.ofReal_le_ofReal fc))
  have forward := lift _ (by positivity) f.1 f.2
  rw [ENNReal.ofReal_add (div_nonneg hp.le rp.le) (by positivity)] at forward
  have reverse := lift _ (by positivity) v.1 v.2
  have card : Fintype.card (Slots n m H)=K := by simp [Slots,Cell,K,Nat.mul_assoc]
  have uh : (U:ℝ)≤γ*H := Ufee.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show N≤H by omega)) gp.le)
  have uh' := ENNReal.ofReal_le_ofReal uh
  have un' := ENNReal.ofReal_le_ofReal Ufee
  simp only [ENNReal.ofReal_mul gp.le,ENNReal.ofReal_natCast] at uh' un'
  refine ⟨p,⟨⟨N,k,kp,rs,room,repeats,un',?_,forward.1,forward.2,?_,?_⟩⟩⟩
  · exact (ENNReal.div_le_iff (by exact_mod_cast Hpos.ne' : (H:ℝ≥0∞)≠0) (by finiteness)).mpr uh'
  · simpa only [p,card] using reverse.1
  · simpa only [p,card] using reverse.2

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
