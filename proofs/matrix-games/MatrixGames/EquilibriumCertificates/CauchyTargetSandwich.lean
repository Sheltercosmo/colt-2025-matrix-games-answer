import MatrixGames.EquilibriumCertificates.CauchyOracleResolution
import MatrixGames.EquilibriumCertificates.ShiftedWindowProbabilities

/-! # A rational-center finite optimization for every Cauchy-oracle board -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Behavioral BlockContrast OracleBudget
open scoped NNReal ENNReal
noncomputable section
variable {n m N H : ℕ} {η ξ ε δ e : ℚ}

theorem shifted_physical_value {A B : Fin n→Fin m→ℝ} (yp : 0<η) (xp : 0<ξ) (W : Finset ℤ)
    (o : Cell n m→ℝ) (h r : ℝ) (rp : 0<r) {κ : ℝ} (near : ∀ i j,|A i j-B i j|≤κ)
    (np : 0<N) (hp : 0<H) (ε α : ℝ) (U : ℕ) :
    let D := gridEncoder W o h r rp
    let b := (H+U:ℕ)*((H*n*m:ℕ)*ENNReal.ofReal (κ/(2*r)))
    physicalValue D yp xp A ε α U H N ≤ physicalValue D yp xp B ε α U H N+b := by
  let D := gridEncoder W o h r rp
  let b := (H+U:ℕ)*((H*n*m:ℕ)*ENNReal.ofReal (κ/(2*r)))
  let S := {T : Public (Cell n m) W n m N H // physicalGood T D yp xp ε α}
  change (⨅ T:S,physicalPrice T.1 D yp xp A ε U) ≤ (⨅ T:S,physicalPrice T.1 D yp xp B ε U)+b
  rw [ENNReal.iInf_add]; apply iInf_mono; intro T
  apply iSup_le; intro f
  let P := symbolLaw D (netOracle A yp xp f)
  let Q := symbolLaw D (netOracle B yp xp f)
  have z := (observable_transfer T.1 np hp P Q (fun a => (shifted_board_symbols yp xp f W o h r rp near a).1) A ε U).2
  exact z.trans (add_le_add_right (le_iSup (fun f : Cell n m→NetMember η ξ =>
    ENNReal.ofReal (observableCost T.1 (channel D (netOracle B yp xp f)) ε U)) f) b)

def cauchyValue {A : Fin n→Fin m→ℝ} (b : CauchyBoard A) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) : ℝ≥0∞ :=
  let g := compute n m η ε δ e
  let R := rationalCenter b g e
  let o : Cell n m→ℝ := fun a => (R a.1 a.2:ℝ)
  plannedWindow (window (g.windowBins+1)) o (fun i j => (R i j:ℝ)) yp ep dp acc

theorem cauchy_oracle_sandwich [NeZero n] [NeZero m] {A : Fin n→Fin m→ℝ} (b : CauchyBoard A)
    (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    let V := cauchyValue b yp ep dp acc
    V≤T+ENNReal.ofReal (4*(e:ℝ)) ∧ T≤V+ENNReal.ofReal (3*(e:ℝ)) := by
  let g := compute n m η ε δ e
  have certified : Certified n m η ε δ e g := compute_certified n m yp ep dp acc
  let κ := centerTolerance g n m e
  let B (i : Fin n) (j : Fin m) := (rationalCenter b g e i j:ℝ)
  let W := window (g.windowBins+1)
  let o : Cell n m→ℝ := fun a => B a.1 a.2
  let H := g.horizon
  let U := sweepLength n m g.backup
  let K := H*n*m
  let C := H+U
  let r := (g.r:ℝ)
  have hp : 0<(g.h:ℝ) := by exact_mod_cast certified.hpos
  have rp : 0<r := by dsimp [r]; exact_mod_cast certified.rpos
  have Hp : 0<H := by dsimp [H]; rw [certified.horizon_eq]; omega
  have acc' : 0<(e:ℝ) := by exact_mod_cast acc
  have cs := center_spec g n m acc certified.rpos certified.hpos
  have close (i j) : |A i j-B i j|≤(κ:ℝ) := (b.accurate _ i j).trans (by
    change 1/(((centerLevel g n m e:ℕ):ℝ)+1)≤(κ:ℝ); have v := (Rat.cast_le (K:=ℝ)).mpr cs.2.2.1
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast,κ] using v)
  have windowOK := outside_near_center (H:=H) o (fun a => A a.1 a.2) hp g.windowBins
    (fun i => (close i.1 i.2).trans (by exact_mod_cast cs.2.1))
  let D := gridEncoder W o (g.h:ℝ) r rp
  let f := fun X => physicalValue D yp certified.ξpos X (ε:ℝ) ((δ:ℝ)+3*(g.γ:ℝ)) U H g.reports
  let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
  have middle := finite_oracle_sandwich_at W o A yp ep dp acc windowOK
  change f A≤T+ENNReal.ofReal (3*(e:ℝ)) ∧ T≤f A+ENNReal.ofReal (2*(e:ℝ)) at middle
  let amount := (C:ℝ≥0∞)*((K:ℝ≥0∞)*ENNReal.ofReal ((κ:ℝ)/(2*r)))
  have sh : f A≤f B+amount := shifted_physical_value yp certified.ξpos W o _ _ rp close certified.reports_pos Hp _ _ U
  have sh' : f B≤f A+amount := shifted_physical_value yp certified.ξpos W o _ _ rp
    (fun i j => by simpa only [abs_sub_comm (B i j)] using close i j) certified.reports_pos Hp _ _ U
  have price : amount≤ENNReal.ofReal (e:ℝ) := by
    have rational : (C:ℝ)*((K:ℝ)*((κ:ℝ)/(2*r)))≤(e:ℝ) := by dsimp [C,K,H,U,r,κ]; exact_mod_cast cs.2.2.2
    have z := ENNReal.ofReal_le_ofReal rational
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg C),ENNReal.ofReal_mul (Nat.cast_nonneg K),ENNReal.ofReal_natCast] using z
  change f B ≤ T+_ ∧ T≤f B+_
  constructor
  · exact sh'.trans ((add_le_add middle.1 price).trans_eq (by
      rw [add_assoc,←ENNReal.ofReal_add (by positivity) acc'.le]; congr 2; ring))
  · exact middle.2.trans ((add_le_add_right (sh.trans (add_le_add_left price _)) _).trans_eq (by
      rw [add_assoc,←ENNReal.ofReal_add acc'.le (by positivity)]; congr 2; ring))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
