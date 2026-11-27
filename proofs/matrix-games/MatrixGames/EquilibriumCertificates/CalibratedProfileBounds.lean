import MatrixGames.EquilibriumCertificates.LocalProfileLower
import MatrixGames.EquilibriumCertificates.LocalProfileCost
import MatrixGames.EquilibriumCertificates.ProfileCalibration

/-! # An actual learner and a lower bound for the calibrated free-center profile -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open MeasureTheory Set FiniteChannel BlockContrast OracleBudget
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
variable {η ε δ e : ℚ}

def denominator (A : Matrix n m) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :=
  plannedValue A yp ep dp acc+ENNReal.ofReal (2*(e:ℝ))

def calibratedValue (n m : ℕ) [NeZero n] [NeZero m] (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :=
  let g := compute n m η ε δ e
  let b := compute_certified n m yp ep dp acc
  let W := window (g.windowBins+padding g n m η e)
  value (n:=n) (m:=m) W ((scanRadius g n m η e:ℝ)+1) (g.h:ℝ) (g.r:ℝ) (by exact_mod_cast b.rpos) yp b.ξpos
    (ε:ℝ) ((δ:ℝ)+3*(g.γ:ℝ)) (sweepLength n m g.backup) g.horizon g.reports
    (fun A => denominator A yp ep dp acc)

private theorem castMul (u : ℕ) (a : ℝ) : (u:ℝ≥0∞)*ENNReal.ofReal a=ENNReal.ofReal ((u:ℝ)*a) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg u),ENNReal.ofReal_natCast]

set_option maxHeartbeats 2500000 in
theorem calibrated_bounds (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (hi : δ<1) (acc : 0<e) :
    let c := sqNN (η:ℝ)
    let R := competitive n m c (ε:ℝ) (δ:ℝ)
    let F := calibratedValue n m yp ep dp acc
    let t := (floorBound n m δ:ℝ)
    let u := (baseCost n m η ε δ:ℝ)
    R ≤ ENNReal.ofReal (u/t) ∧ F ≤ R+ENNReal.ofReal (3*(e:ℝ)/t) ∧
    ∀ f : ℝ, F < ENNReal.ofReal f → ∃ P : Rule n m, globallyCorrect P c (ε:ℝ) (δ:ℝ) ∧
      ruleRatio P c (ε:ℝ) (δ:ℝ) ≤ ENNReal.ofReal f+
        ENNReal.ofReal (((n*m:ℕ)+f*(5*(e:ℝ))+3*(e:ℝ))/t) := by
  let g := compute n m η ε δ e
  have b : Certified n m η ε δ e g := compute_certified n m yp ep dp acc
  let t := (floorBound n m δ:ℝ)
  let c := sqNN (η:ℝ)
  let H := g.horizon
  let U := sweepLength n m g.backup
  let B := sweepLength n m g.cheapReps
  let K := H*n*m
  let r := (g.r:ℝ)
  let h := (g.h:ℝ)
  let γ := (g.γ:ℝ)
  let q := (g.q:ℝ)
  let T (A : Matrix n m) := pointwise A c (ε:ℝ) (δ:ℝ)
  let R := competitive n m c (ε:ℝ) (δ:ℝ)
  let F := calibratedValue n m yp ep dp acc
  let d (A : Matrix n m) := denominator A yp ep dp acc
  let W := window (g.windowBins+padding g n m η e)
  let s := (scanRadius g n m η e:ℝ)
  have tp : 0<t := by dsimp [t]; exact_mod_cast floor_positive n m hi
  have yp' : 0<(η:ℝ) := by exact_mod_cast yp
  have ep' : 0<(ε:ℝ) := by exact_mod_cast ep
  have dp' : 0<(δ:ℝ) := by exact_mod_cast dp
  have ae : 0<(e:ℝ) := by exact_mod_cast acc
  have cp : 0<c := by change 0<(η:ℝ)^2; positivity
  have gp : 0<γ := by dsimp [γ]; exact_mod_cast b.γpos
  have qp : 0<q := by dsimp [q]; exact_mod_cast b.qpos
  have rp : 0<r := by dsimp [r]; exact_mod_cast b.rpos
  have hp : 0<h := by dsimp [h]; exact_mod_cast b.hpos
  have small : r<(η:ℝ) := by dsimp [r]; exact_mod_cast b.small
  have Hpos : 0<H := by dsimp [H]; rw [b.horizon_eq]; omega
  have floor (A : Matrix n m) : ENNReal.ofReal t≤T A := floor_pointwise A c _ dp.le hi.le
  have safe₀ := sweep_global (n:=n) (m:=m) b.cheap_pos ep' (half_pos dp') cp b.cheap_budget
  have safe : globallyCorrect (sweep g.cheapReps : Rule n m) c (ε:ℝ) (δ:ℝ) :=
    fun A E => ⟨(safe₀ A E).1,(safe₀ A E).2.trans (ENNReal.ofReal_le_ofReal (half_le_self dp'.le))⟩
  have ord (A : Matrix n m) : T A ≤ (B:ℝ≥0∞) :=
    (pointwise_mono_error A c _ (half_le_self dp'.le)).trans
      (by simpa only [B,sweepLength_eq] using pointwise_le_sweep A b.cheap_pos ep' (half_pos dp') cp b.cheap_budget)
  have fin (A) := ne_top_of_le_ne_top (ENNReal.natCast_ne_top B) (ord A)
  have dd (A : Matrix n m) : T A≤d A ∧ d A≤T A+ENNReal.ofReal (5*(e:ℝ)) := by
    have v := finite_oracle_sandwich A yp ep dp acc
    refine ⟨v.2,(add_le_add_right v.1 _).trans_eq ?_⟩
    rw [add_assoc,←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
  have dfin (A) := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨fin A,ENNReal.ofReal_ne_top⟩) (dd A).2
  have tp' := ENNReal.ofReal_pos.mpr tp
  have ceiling : R≤ENNReal.ofReal ((B:ℝ)/t) := by
    rw [ENNReal.ofReal_div_of_pos tp,ENNReal.ofReal_natCast]
    exact competitive_ceiling c _ _ tp' ENNReal.ofReal_ne_top floor fin safe
  have eqB : B=baseCost n m η ε δ := rfl
  change R≤ENNReal.ofReal ((baseCost n m η ε δ:ℝ)/t) ∧ F≤R+_ ∧ _
  refine ⟨eqB ▸ ceiling,?_,?_⟩
  · let mesh := (K:ℝ)*(h/r+r/(2*(η:ℝ)))
    have meshEq : (K:ℝ≥0∞)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))=ENNReal.ofReal mesh := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),castMul]
    have mg : mesh≤γ := by dsimp [mesh,K,H,h,r,γ]; exact_mod_cast b.risk_mesh
    have mp : (H:ℝ)*mesh≤(e:ℝ) := by dsimp [mesh,K,H,h,r]; exact_mod_cast b.price_mesh
    have cap : (U:ℝ≥0∞)≤ENNReal.ofReal q*(g.cutoff:ℕ) := by
      have u : (U:ℝ)≤q*(g.cutoff:ℝ) := by dsimp [U,q]; exact_mod_cast b.cap_budget
      simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_mul qp.le] using ENNReal.ofReal_le_ofReal u
    let tail := 2*Real.exp (-((g.windowBins:ℝ)*h)^2/(2*((η:ℝ)^2+r^2)))
    have eb : (U:ℝ≥0∞)*((K:ℝ≥0∞)*ENNReal.ofReal tail)≤ENNReal.ofReal (e:ℝ) := by
      rw [castMul,castMul]; exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc,U,K,H,h,r,tail] using b.overflow)
    have ed : (H:ℝ≥0∞)*((K:ℝ≥0∞)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ)))))≤ENNReal.ofReal (e:ℝ) := by
      rw [meshEq,castMul]; exact ENNReal.ofReal_le_ofReal mp
    have budget := (add_le_add ed eb).trans_eq (show ENNReal.ofReal (e:ℝ)+ENNReal.ofReal (e:ℝ)=
        ENNReal.ofReal (2*(e:ℝ)/t)*ENNReal.ofReal t by
      rw [←ENNReal.ofReal_add ae.le ae.le,←ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ tp.ne',two_mul])
    have low := value_le_competitive yp b.ξpos ep' dp'.le gp rp small hp b.enough_reports b.backup_pos
      g.cutoff g.windowBins (padding g n m η e) (scan_constants g yp acc b.hpos).1 b.horizon_eq b.backup_budget cap
      (meshEq.le.trans (ENNReal.ofReal_le_ofReal mg)) d (ENNReal.ofReal t) (ENNReal.ofReal (2*(e:ℝ)/t))
      tp' floor (fun A => (dd A).1) dfin budget
    change F≤(1+ENNReal.ofReal q)*R+ENNReal.ofReal (2*(e:ℝ)/t) at low
    have pb : q*(B:ℝ)≤(e:ℝ) := by dsimp [q,B]; exact_mod_cast b.cap_price
    have aux : ENNReal.ofReal q*R≤ENNReal.ofReal ((e:ℝ)/t) := by
      apply (mul_le_mul_left' ceiling _).trans
      rw [←ENNReal.ofReal_mul qp.le]; apply ENNReal.ofReal_le_ofReal
      rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right pb tp.le
    rw [add_mul,one_mul,add_assoc] at low
    exact low.trans (add_le_add_left ((add_le_add_right aux _).trans_eq (by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)) _)
  · intro f above
    have fp : 0<f := ENNReal.ofReal_pos.mp (zero_le F |>.trans_lt above)
    let z := (K:ℝ)*((g.ξ:ℝ)/(2*r))
    have zg : z≤γ := by dsimp [z,K,H,r,γ]; exact_mod_cast b.risk_noise
    have cz : ((H+U:ℕ):ℝ)*z≤(e:ℝ) := by dsimp [z,K,H,U,r]; exact_mod_cast b.price_noise
    have net := ENNReal.ofReal_le_ofReal zg
    have net' : (K:ℝ≥0∞)*ENNReal.ofReal ((g.ξ:ℝ)/(2*r))≤ENNReal.ofReal γ := by
      rw [castMul]; exact net
    obtain ⟨P,safeP,cost⟩ := learner_of_profile yp b.ξpos dp'.le ep' gp rp (show 0≤s from Nat.cast_nonneg _)
      W Hpos b.reports_pos b.backup_pos b.backup_budget d (fun B => tp'.trans_le ((floor B).trans (dd B).1)) dfin net' above
    obtain ⟨M,ok,priceM⟩ := corrected_cost P safeP cp ep' dp' gp b.cheap_pos b.cheap_budget
    have mix : 10*γ*(B:ℝ)/(δ:ℝ)≤(e:ℝ) := by dsimp [γ,B]; exact_mod_cast b.mix_price
    have netCost : ((H+U:ℕ):ℝ≥0∞)*((K:ℝ≥0∞)*ENNReal.ofReal ((g.ξ:ℝ)/(2*r)))≤ENNReal.ofReal (e:ℝ) := by
      rw [castMul,castMul]; exact ENNReal.ofReal_le_ofReal cz
    have scanCost : ((H+U:ℕ):ℝ≥0∞)*((n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-s^2/(2*(η:ℝ)^2))))≤ENNReal.ofReal (e:ℝ) := by
      rw [castMul,castMul]; exact ENNReal.ofReal_le_ofReal (by simpa only [←mul_assoc] using (scan_constants g yp acc b.hpos).2)
    let v := ((n*m:ℕ):ℝ)+f*(5*(e:ℝ))+3*(e:ℝ)
    have all (A) (E : CellLaws A c) : expected M E≤ENNReal.ofReal f*T A+ENNReal.ofReal v := by
      have upper := (priceM A E).trans (add_le_add (cost A E) (ENNReal.ofReal_le_ofReal mix))
      have c1 := mul_le_mul_left' (dd A).2 (ENNReal.ofReal f)
      have c2 := add_le_add (add_le_add (add_le_add_left (add_le_add c1 netCost) ((n*m:ℕ):ℝ≥0∞)) scanCost) (le_refl (ENNReal.ofReal (e:ℝ)))
      refine upper.trans (c2.trans_eq ?_)
      rw [mul_add]; unfold v
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_natCast,ENNReal.ofReal_mul fp.le,show 3*(e:ℝ)=(e:ℝ)+e+e by ring,
        ENNReal.ofReal_add (by positivity) ae.le, ENNReal.ofReal_add ae.le ae.le]
      ring
    refine ⟨M,ok,?_⟩
    have rem := normalize_rule M (ENNReal.ofReal t) tp' ENNReal.ofReal_ne_top floor fin (ENNReal.ofReal f) (ENNReal.ofReal v) all
    change ruleRatio M c (ε:ℝ) (δ:ℝ) ≤ ENNReal.ofReal f + ENNReal.ofReal (v/t)
    rw [ENNReal.ofReal_div_of_pos tp]
    exact rem

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile

