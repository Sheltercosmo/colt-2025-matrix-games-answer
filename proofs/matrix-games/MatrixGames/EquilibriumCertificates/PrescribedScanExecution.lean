import MatrixGames.EquilibriumCertificates.CalibratedProfileDecision
import MatrixGames.EquilibriumCertificates.LocalProfilePolicyFormula

/-! # Operational guarantees for prescribed scan-selected policy tables -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open Set OrderedRing FiniteChannel Behavioral BlockContrast OracleBudget
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)] {η ε δ e : ℚ}

def prescribedRule (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e)
    (T : Scan.Labels n m→(experimentGrid n m η ε δ e true).Tree n m) : Rule n m :=
  let g := compute n m η ε δ e
  let b := compute_certified n m yp ep dp acc
  correctedRule (scanTableRule b.reports_pos T (g.h:ℝ) (g.r:ℝ) (Rat.cast_pos.mpr b.rpos) g.backup) δ g.γ g.cheapReps

private theorem castMul (u : ℕ) (a : ℝ) : (u:ℝ≥0∞)*ENNReal.ofReal a=ENNReal.ofReal ((u:ℝ)*a) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg u),ENNReal.ofReal_natCast]

set_option maxHeartbeats 2000000 in
theorem prescribedRule_spec (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (acc : 0<e) {f : ℝ} (fp : 0<f)
    (tables : Scan.Labels n m→(experimentGrid n m η ε δ e true).Tree n m)
    (fits : ∀ z, fitsCenter (experimentGrid n m η ε δ e true) (experimentGrid n m η ε δ e false)
      (experimentGrid_valid yp ep dp acc true) (experimentGrid_valid yp ep dp acc false) (tables z)
      (fun i => (z i:ℝ)) f (boxRadius n m η ε δ e) ((2*e:ℚ):ℝ)) :
    let P := prescribedRule yp ep dp acc tables
    let c := sqNN (η:ℝ)
    globallyCorrect P c ε δ ∧ ruleRatio P c ε δ ≤ ENNReal.ofReal f+
      ENNReal.ofReal ((((n*m:ℕ):ℝ)+f*(5*(e:ℝ))+3*(e:ℝ))/(floorBound n m δ:ℝ)) := by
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
  let T (A : Matrix n m) := pointwise A c (ε:ℝ) (δ:ℝ)
  let d (A : Matrix n m) := denominator A yp ep dp acc
  let W := window (g.windowBins+padding g n m η e)
  let s := (scanRadius g n m η e:ℝ)
  have tp : 0<t := by dsimp [t]; exact_mod_cast floor_positive n m di
  have yp' : 0<(η:ℝ) := by exact_mod_cast yp
  have ep' : 0<(ε:ℝ) := by exact_mod_cast ep
  have dp' : 0<(δ:ℝ) := by exact_mod_cast dp
  have ae : 0<(e:ℝ) := by exact_mod_cast acc
  have cp : 0<c := by change 0<(η:ℝ)^2; positivity
  have gp : 0<γ := by dsimp [γ]; exact_mod_cast b.γpos
  have rp : 0<r := by dsimp [r]; exact_mod_cast b.rpos
  have Hpos : 0<H := by dsimp [H]; rw [b.horizon_eq]; omega
  have floor (A : Matrix n m) : ENNReal.ofReal t≤T A := floor_pointwise A c _ dp.le di.le
  have ord (A : Matrix n m) : T A ≤ (B:ℝ≥0∞) :=
    (pointwise_mono_error A c _ (half_le_self dp'.le)).trans
      (by simpa only [B,sweepLength_eq] using pointwise_le_sweep A b.cheap_pos ep' (half_pos dp') cp b.cheap_budget)
  have fin (A) := ne_top_of_le_ne_top (ENNReal.natCast_ne_top B) (ord A)
  have dd (A : Matrix n m) : T A≤d A ∧ d A≤T A+ENNReal.ofReal (5*(e:ℝ)) := by
    have v := finite_oracle_sandwich A yp ep dp acc
    refine ⟨v.2,(add_le_add_right v.1 _).trans_eq ?_⟩
    rw [add_assoc,←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
  have tp' := ENNReal.ofReal_pos.mpr tp

  have nR (z) : physicalGood (tables z) (gridEncoder W (fun i => (z i:ℝ)) h r rp) yp b.ξpos ε ((δ:ℝ)+3*γ) := by
    have h := (fits z).1
    simpa only [GridSpec.safe,GridSpec.encoder,experimentGrid,Bool.true_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using h
  have localCost z (A : Matrix n m) (inside : near (fun i => (z i:ℝ)) (s+1) A) :
      physicalPrice (tables z) (gridEncoder W (fun i => (z i:ℝ)) h r rp) yp b.ξpos A ε U≤ENNReal.ofReal f*d A := by
    have h := (fits z).2 A (by simpa only [boxRadius,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] using inside)
    rw [inner_denominator yp ep dp acc] at h; exact h
  let P := scanTableRule b.reports_pos tables h r rp g.backup
  let M := correctedRule P (δ:ℝ) γ g.cheapReps
  let z := (K:ℝ)*((g.ξ:ℝ)/(2*r))
  have zg : z≤γ := by dsimp [z,K,H,r,γ]; exact_mod_cast b.risk_noise
  have cz : ((H+U:ℕ):ℝ)*z≤(e:ℝ) := by dsimp [z,K,H,U,r]; exact_mod_cast b.price_noise
  have net := ENNReal.ofReal_le_ofReal zg
  have net' : (K:ℝ≥0∞)*ENNReal.ofReal ((g.ξ:ℝ)/(2*r))≤ENNReal.ofReal γ := by
    rw [castMul]; exact net
  obtain ⟨safeP,cost⟩ := scanTableRule_spec yp b.ξpos dp'.le ep' gp rp (show 0≤s from Nat.cast_nonneg _) W Hpos b.reports_pos b.backup_pos
    b.backup_budget d net' (ENNReal.ofReal f) tables nR localCost
  obtain ⟨ok,priceM⟩ := correctedRule_cost P safeP cp ep' dp' gp b.cheap_pos b.cheap_budget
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
  refine ⟨ok,?_⟩
  have rem := normalize_rule M (ENNReal.ofReal t) tp' ENNReal.ofReal_ne_top floor fin (ENNReal.ofReal f) (ENNReal.ofReal v) all
  change ruleRatio M c (ε:ℝ) (δ:ℝ) ≤ ENNReal.ofReal f + ENNReal.ofReal (v/t)
  rw [ENNReal.ofReal_div_of_pos tp]
  exact rem


omit [Nontrivial (Fin n)] [Nontrivial (Fin m)] in
theorem scanTableRule_output {W : Finset ℤ} {H N : ℕ} (hN : 0<N) (T : Scan.Labels n m→Public (Cell n m) W n m N H)
    (h r : ℝ) (rp : 0<r) (k : ℕ) (w : Tape n m) :
    let P := scanTableRule hN T h r rp k
    let z := Scan.rounded (Scan.initial w)
    let D := tabulator hN (T z) (gridEncoder W (fun i => (z i:ℝ)) h r rp)
    let record := result D (Scan.future w)
    let t := Scan.length n m+chargedTime (sweepLength n m k) record
    firstStop P t w ∧ P.advice t (atStage P w t)=record.2.elim (trueRescue record.1 k (Scan.future w)) id := by
  dsimp only
  constructor
  · exact Scan.first_after _ w (first_at_charge _ _ _)
  · exact (Scan.advice_after _ w _).trans (learner_recommendation _ _ _)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile

