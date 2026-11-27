import MatrixGames.EquilibriumCertificates.LocalWindowBudget
import MatrixGames.EquilibriumCertificates.ScanSelectedRisk
import MatrixGames.EquilibriumCertificates.FiniteTableOracle

/-! # A common learner from local finite tables

The initial scan selects a center before the adaptive table starts.
Every table meets its error constraint globally, even when this center
misses the true board. Only its expected query cost uses the local box.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open MeasureTheory Set Behavioral FiniteChannel Scan BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m H N k : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ} {ε δ γ h r s : ℝ}

def scanTableRule {W : Finset ℤ} (np : 0<N) (T : Labels n m→Public (Cell n m) W n m N H)
    (h r : ℝ) (rp : 0<r) (k : ℕ) : Rule n m :=
  Scan.select fun z => tableRule np (T z) (gridEncoder W (fun i => (z i:ℝ)) h r rp) k

theorem scanTableRule_spec (yp : 0<η) (xp : 0<ξ) (dp : 0≤δ) (ep : 0<ε) (gp : 0<γ) (rp : 0<r) (sp : 0≤s)
    (W : Finset ℤ) (hp : 0<H) (np : 0<N) (kp : 0<k)
    (sweepBudget : 8*(η:ℝ)^2*Real.log (2*n*m/γ)≤(k:ℝ)*ε^2)
    (d : Matrix n m→ℝ≥0∞)
    (netRisk : (H*n*m:ℕ)*ENNReal.ofReal ((ξ:ℝ)/(2*r))≤ENNReal.ofReal γ)
    (f : ℝ≥0∞) (T : Labels n m→Public (Cell n m) W n m N H)
    (safeTable : ∀ z,physicalGood (T z) (gridEncoder W (fun i => (z i:ℝ)) h r rp) yp xp ε (δ+3*γ))
    (localCost : ∀ z (A : Matrix n m), near (fun i => (z i:ℝ)) (s+1) A →
      physicalPrice (T z) (gridEncoder W (fun i => (z i:ℝ)) h r rp) yp xp A ε (sweepLength n m k)≤f*d A) :
    let U := sweepLength n m k
    let C := H+U
    let net := (C:ℝ≥0∞)*((H*n*m:ℕ)*ENNReal.ofReal ((ξ:ℝ)/(2*r)))
    let miss := (n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-s^2/(2*(η:ℝ)^2)))
    let P := scanTableRule np T h r rp k
    globallyCorrect P (sqNN (η:ℝ)) ε (δ+5*γ) ∧ ∀ A (E : CellLaws A (sqNN (η:ℝ))),
      expected P E ≤ (n*m:ℕ)+(f*d A+net)+C*miss := by
  let c := sqNN (η:ℝ)
  have yp' : 0<(η:ℝ) := by exact_mod_cast yp
  have cp : 0<c := by change 0<(η:ℝ)^2; positivity
  let U := sweepLength n m k
  let C := H+U
  let w (z : Labels n m) : Cell n m→ℝ := fun i => (z i:ℝ)
  let D (z : Labels n m) := gridEncoder W (w z) h r rp
  let P (z : Labels n m) := tableRule np (T z) (D z) k
  have reached (z) := (tableRule_spec np (T z) (D z) k kp).1
  have stats (z) := (tableRule_spec np (T z) (D z) k kp).2
  have cap (z) : before (P z) (C+1) := fun ω => by
    obtain ⟨t,le,st⟩ := reached z ω
    exact ⟨t,Nat.lt_succ_of_le le,st⟩
  have valid (z) : globallyCorrect (P z) c ε (δ+5*γ) := by
    intro A E
    obtain ⟨g,net,_⟩ := net_transfer (T z) np hp yp xp E (w z) h r rp ε U
    have good := (safeTable z A g)
    have bound := (stats z A c E ε).2 γ ep gp cp sweepBudget
    refine ⟨Filter.Eventually.of_forall (fun ω => by obtain ⟨t,_,st⟩ := reached z ω; exact ⟨t,st.1⟩),?_⟩
    refine bound.trans ((add_le_add_right (net.trans (add_le_add (ENNReal.ofReal_le_ofReal good) netRisk)) _).trans_eq ?_)
    rw [←ENNReal.ofReal_add (by positivity) gp.le,←ENNReal.ofReal_add (by positivity) gp.le]; congr 1; ring
  refine ⟨scan_correct P cap valid,?_⟩
  intro A E
  let net := (C:ℝ≥0∞)*((H*n*m:ℕ)*ENNReal.ofReal ((ξ:ℝ)/(2*r)))
  have around (x : Scan.Board n m) (good : x∈insideScan A (s+1)) : expected (P (rounded x)) E ≤ f*d A+net := by
    let z := rounded x
    obtain ⟨g,_,cost⟩ := net_transfer (T z) np hp yp xp E (w z) h r rp ε U
    have high := localCost z A good
    have peak := le_iSup (fun g : Cell n m→NetMember η ξ => ENNReal.ofReal (observableCost (T z)
      (channel (D z) (netOracle A yp xp g)) ε U)) g
    exact (stats z A c E ε).1.le.trans (cost.trans (add_le_add_right (peak.trans high) _))
  have whole (x : Scan.Board n m) : expected (P (rounded x)) E ≤ C := by
    have lim (ω : Tape n m) : count (P (rounded x)) ω ≤ C := by
      obtain ⟨t,le,st⟩ := reached (rounded x) ω
      rw [count_eq_firstStop _ _ st]; exact_mod_cast le
    exact (lintegral_mono lim).trans_eq (by simp)
  have bound := scan_local_price P cap E (insideScan A (s+1)) (insideScan_m ..) (f*d A+net) C around whole
  have miss := scan_miss E sp
  have size : length n m=n*m := by simp [length,Cell]
  simpa only [size] using bound.trans (add_le_add_left (mul_le_mul_left' miss (C:ℝ≥0∞)) _)

theorem learner_of_profile (yp : 0<η) (xp : 0<ξ) (dp : 0≤δ) (ep : 0<ε) (gp : 0<γ) (rp : 0<r) (sp : 0≤s)
    (W : Finset ℤ) (hp : 0<H) (np : 0<N) (kp : 0<k)
    (sweepBudget : 8*(η:ℝ)^2*Real.log (2*n*m/γ)≤(k:ℝ)*ε^2)
    (d : Matrix n m→ℝ≥0∞) (dpos : ∀ B,0<d B) (dfin : ∀ B,d B≠⊤)
    (netRisk : (H*n*m:ℕ)*ENNReal.ofReal ((ξ:ℝ)/(2*r))≤ENNReal.ofReal γ)
    {f : ℝ≥0∞} (above : value W (s+1) h r rp yp xp ε (δ+3*γ) (sweepLength n m k) H N d < f) :
    let U := sweepLength n m k
    let C := H+U
    let net := (C:ℝ≥0∞)*((H*n*m:ℕ)*ENNReal.ofReal ((ξ:ℝ)/(2*r)))
    let miss := (n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-s^2/(2*(η:ℝ)^2)))
    ∃ P : Rule n m, globallyCorrect P (sqNN (η:ℝ)) ε (δ+5*γ) ∧ ∀ A (E : CellLaws A (sqNN (η:ℝ))),
      expected P E ≤ (n*m:ℕ)+(f*d A+net)+C*miss := by
  let U := sweepLength n m k
  let w (z : Labels n m) : Cell n m→ℝ := fun i => (z i:ℝ)
  let D (z : Labels n m) := gridEncoder W (w z) h r rp
  let S (z : Labels n m) := {T : Public (Cell n m) W n m N H // physicalGood T (D z) yp xp ε (δ+3*γ)}
  have enough (z : Labels n m) : ∃ t : S z,price t.1 (w z) (s+1) h r rp yp xp ε U d<f :=
    iInf_lt_iff.mp ((le_iSup (fun o : Cell n m→ℝ => localValue W o (s+1) h r rp yp xp ε (δ+3*γ) U H N d) (w z)).trans_lt above)
  choose T choice using enough
  have bill z A (ok : near (w z) (s+1) A) := ratio_of_local (T z).1 (w z) (s+1) h r rp yp xp ε U d ok (dpos A) (dfin A)
  have spec := scanTableRule_spec yp xp dp ep gp rp sp W hp np kp sweepBudget d netRisk f (fun z => (T z).val)
    (fun z => (T z).property) (fun z A ok => (bill z A ok).trans (mul_le_mul_right' (choice z).le _))
  exact ⟨_,spec⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
