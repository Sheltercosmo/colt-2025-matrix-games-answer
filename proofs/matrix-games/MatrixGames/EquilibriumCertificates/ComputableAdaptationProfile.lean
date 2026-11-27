import MatrixGames.EquilibriumCertificates.CalibratedProfileDecision
import MatrixGames.EquilibriumCertificates.LocalAdaptationTheorem

/-! # A certified algorithm for the manuscript's free-center adaptation profile -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel LocalProfile
open scoped ENNReal
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
  {η ε δ e a accuracy : ℚ}

def profileCap (n m : ℕ) (η ε δ e : ℚ) := ratioCeiling n m η ε δ + 3*e/floorBound n m δ

/-- Rational endpoints from bisection of the closed free-center sentence. -/
def profileBracket (n m : ℕ) (η ε δ e accuracy : ℚ) : ℚ×ℚ :=
  let cap := profileCap n m η ε δ e
  bisect (decideProfile n m η ε δ e) (roundsFor 0 cap accuracy) (0,cap)

theorem profileBracket_correct (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (acc : 0<e) (prec : 0<accuracy) :
    let F := calibratedValue n m yp ep dp acc
    let b := profileBracket n m η ε δ e accuracy
    (b.1:ℝ)≤F.toReal ∧ F.toReal≤(b.2:ℝ) ∧ b.2-b.1≤accuracy ∧ F≠⊤ := by
  let F := calibratedValue n m yp ep dp acc
  let c := profileCap n m η ε δ e
  let v := F.toReal
  have tp := floor_positive (m:=m) (n:=n) di
  have t : 0<(floorBound n m δ:ℝ) := Rat.cast_pos.mpr tp
  have en : 0<(e:ℝ) := Rat.cast_pos.mpr acc
  have b := calibrated_bounds (n:=n) (m:=m) yp ep dp di acc
  have cap : F≤ENNReal.ofReal (c:ℝ) := by
    refine b.2.1.trans ((add_le_add_right b.1 _).trans_eq ?_)
    simp only [c,profileCap,ratioCeiling,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
    exact (ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg _) t.le) (by positivity)).symm
  have cn : 0≤c := by dsimp [c,profileCap,ratioCeiling]; positivity
  have fin : F≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cap
  let test := decideProfile n m η ε δ e
  have yes (q : ℚ) (qn : 0≤q) (_ : q≤c) (pass : test q=true) : v≤(q:ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (Rat.cast_nonneg.mpr qn) ((decideProfile_iff yp ep dp acc qn).mp pass)
  have no (q : ℚ) (qn : 0≤q) (_ : q≤c) (fail : test q=false) : (q:ℝ)≤v := by
    have strict : ENNReal.ofReal (q:ℝ)<F := lt_of_not_ge (fun le => by
      have positive := (decideProfile_iff yp ep dp acc qn).mpr le
      change test q=true at positive; rw [fail] at positive; contradiction)
    simpa only [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr qn)] using ENNReal.toReal_mono fin strict.le
  have br := bisect_encloses test (roundsFor 0 c accuracy) (v:=v) (l:=0) (u:=c)
    ⟨by simpa only [Rat.cast_zero] using ENNReal.toReal_nonneg (a:=F),ENNReal.toReal_le_of_le_ofReal (Rat.cast_nonneg.mpr cn) cap⟩ yes no
  refine ⟨br.1,br.2,?_,fin⟩
  exact (bisect_width test _ 0 c).le.trans (width_at_rounds 0 c prec)

def adaptationBracket (n m : ℕ) (η ε δ a accuracy : ℚ) : ℚ×ℚ :=
  profileBracket n m η ε δ (tolerance n m η ε δ a) accuracy

/-- Given only public rational data and a requested rational tolerance, the
two returned rationals enclose the free-center profile used in the
competitive characterization with additive cost nm divided by the pointwise floor. -/
theorem adaptationBracket_correct (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1)
    (ap : 0<a) (prec : 0<accuracy) :
    let b := adaptationBracket n m η ε δ a accuracy
    let F := adaptationProfile n m yp ep dp di ap
    (b.1:ℝ)≤F.toReal ∧ F.toReal≤(b.2:ℝ) ∧ b.2-b.1≤accuracy ∧ F≠⊤ :=
  profileBracket_correct yp ep dp di (tolerance_pos (n:=n) (m:=m) (η:=η) (ε:=ε) di ap) prec

end GameUniqueness.EquilibriumCertificates.OrderedRing
