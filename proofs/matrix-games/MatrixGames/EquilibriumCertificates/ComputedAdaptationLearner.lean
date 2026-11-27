import MatrixGames.EquilibriumCertificates.PrescribedScanExecution
import MatrixGames.EquilibriumCertificates.ComputedProfilePolicies

/-! # A single competitive learner from public rational inputs

The finite table at a scan center has computable coordinate approximations.
The operational learner interprets these coordinates as real probabilities and
recommendations in the original Gaussian or sub-Gaussian observation model.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open OrderedRing Behavioral FiniteChannel BlockContrast OracleBudget
open scoped ENNReal NNReal
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
variable {η ε δ a : ℚ}

def localDigits (n m : ℕ) (η ε δ a : ℚ) (z : Scan.Labels n m) :=
  let e := tolerance n m η ε δ a
  let g := experimentGrid n m η ε δ e true
  let k := experimentGrid n m η ε δ e false
  fixedCenterDigits g k (fun i => (z i:ℚ)) (computedPrice n m η ε δ e (a/2))
    (boxRadius n m η ε δ e) (2*e)

noncomputable def localTable (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (ap : 0<a) (z : Scan.Labels n m) :
    (experimentGrid n m η ε δ (tolerance n m η ε δ a) true).Tree n m :=
  (computedPrice_tables (n:=n) (m:=m) yp ep dp di (tolerance_pos (n:=n) (m:=m) di ap)
    (half_pos ap) (fun i => (z i:ℚ))).choose

theorem localDigits_correct (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (ap : 0<a)
    (z : Scan.Labels n m) (j : ℕ) (i) :
    |(localDigits n m η ε δ a z j i:ℝ)-coordinates (localTable yp ep dp di ap z) i|≤(2:ℝ)⁻¹^j :=
  (computedPrice_tables (n:=n) (m:=m) yp ep dp di (tolerance_pos (n:=n) (m:=m) di ap)
    (half_pos ap) (fun i => (z i:ℚ))).choose_spec.2 j i

noncomputable def adaptationLearner (n m : ℕ) [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (ap : 0<a) : Rule n m :=
  prescribedRule yp ep dp (tolerance_pos di ap) (localTable yp ep dp di ap)

set_option maxHeartbeats 1800000 in
/-- One and the same matrix-independent rule is correct on all feedback laws,
and its worst competitive ratio is controlled by the computed local profile.
Every finite table used in this rule has the public rational Cauchy name
`localDigits`. -/
theorem adaptationLearner_correct (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (ap : 0<a) (small : a≤1) :
    let F := adaptationProfile n m yp ep dp di ap
    let c := sqNN (η:ℝ)
    let P := adaptationLearner n m yp ep dp di ap
    let t := (floorBound n m δ:ℝ)
    globallyCorrect P c ε δ ∧ ruleRatio P c ε δ≤F+ENNReal.ofReal (((n*m:ℕ):ℝ)/t+2*(a:ℝ)) := by
  let e := tolerance n m η ε δ a
  have acc : 0<e := tolerance_pos di ap
  let F := adaptationProfile n m yp ep dp di ap
  let R := competitive n m (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
  let t := (floorBound n m δ:ℝ)
  let u := (baseCost n m η ε δ:ℝ)
  have tp : 0<t := Rat.cast_pos.mpr (floor_positive n m di)
  have un : 0≤u := Nat.cast_nonneg _
  have ap' : 0<(a:ℝ) := Rat.cast_pos.mpr ap
  have sm : (a:ℝ)≤1 := by exact_mod_cast small
  have scale : (e:ℝ)=(a:ℝ)*t/(100*(1+u/t)) := by simp [e,tolerance,ratioCeiling,t,u]
  obtain ⟨en,_,loss⟩ := loss_ratios tp un ap' sm scale
  obtain ⟨cap,_,_⟩ := calibrated_bounds (n:=n) (m:=m) yp ep dp di acc
  obtain ⟨ff,_,low,_⟩ := local_profile_characterization (n:=n) (m:=m) yp ep dp di ap small
  change F≠⊤ at ff
  have cap' : F.toReal≤u/t+3*(a:ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_toReal ff,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact low.trans (add_le_add_right cap _)
  let f := (computedPrice n m η ε δ e (a/2):ℝ)
  have p := computedPrice_bounds (n:=n) (m:=m) yp ep dp di acc (half_pos ap)
  change F.toReal<f ∧ f≤F.toReal+2*((a/2:ℚ):ℝ) at p
  have fp : 0<f := ENNReal.toReal_nonneg.trans_lt p.1
  have priced : f≤F.toReal+(a:ℝ) := by
    have h := p.2; push_cast at h; linarith
  let T := localTable (n:=n) (m:=m) yp ep dp di ap
  have specs := prescribedRule_spec yp ep dp di acc fp T (fun z => by
    have fit := (computedPrice_tables (n:=n) (m:=m) yp ep dp di acc (half_pos ap) (fun i => (z i:ℚ))).choose_spec.1
    simpa only [Rat.cast_intCast] using fit)
  refine ⟨specs.1,specs.2.trans ?_⟩
  have aux := loss F.toReal cap'
  have monotone : f*(5*(e:ℝ))≤(F.toReal+(a:ℝ))*(5*(e:ℝ)) := mul_le_mul_of_nonneg_right priced (by positivity)
  change ENNReal.ofReal f+ENNReal.ofReal ((((n*m:ℕ):ℝ)+f*(5*(e:ℝ))+3*(e:ℝ))/t) ≤
      F+ENNReal.ofReal (((n*m:ℕ):ℝ)/t+2*(a:ℝ))
  rw [←ENNReal.ofReal_add fp.le (by positivity),←ENNReal.ofReal_toReal ff,←ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have aux' := (div_le_iff₀ tp).mp aux
  rw [add_div,add_div]; nlinarith [div_le_div_of_nonneg_right monotone tp.le,
    show (F.toReal+(a:ℝ))*(5*(e:ℝ))/t+3*(e:ℝ)/t≤(a:ℝ) by
      rw [←add_div]; exact (div_le_iff₀ tp).mpr (by linarith)]

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile

