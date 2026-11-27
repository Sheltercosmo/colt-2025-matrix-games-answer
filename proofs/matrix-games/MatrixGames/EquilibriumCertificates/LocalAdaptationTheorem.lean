import MatrixGames.EquilibriumCertificates.CalibratedProfileBounds
import MatrixGames.EquilibriumCertificates.AllConfidenceDiscovery

/-! # The price of adaptation from a local finite optimization

Every center may choose its own finite table subject to uniform correctness.
A single learner finds a center using one preliminary observation per cell.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open FiniteChannel BlockContrast OracleBudget
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
variable {η ε δ a : ℚ}

def adaptationProfile (n m : ℕ) [NeZero n] [NeZero m] [Nontrivial (Fin n)]
    (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1) (ap : 0<a) :=
  calibratedValue n m yp ep dp (tolerance_pos (n:=n) (m:=m) (η:=η) (ε:=ε) di ap)

theorem local_profile_characterization (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ<1)
    (ap : 0<a) (small : a≤1) :
    let F := adaptationProfile n m yp ep dp di ap
    let c := sqNN (η:ℝ)
    let R := competitive n m c (ε:ℝ) (δ:ℝ)
    let t := (floorBound n m δ:ℝ)
    F≠⊤ ∧ R≠⊤ ∧ F≤R+ENNReal.ofReal (3*(a:ℝ)) ∧ ∃ P : Rule n m,
      globallyCorrect P c (ε:ℝ) (δ:ℝ) ∧
      ruleRatio P c (ε:ℝ) (δ:ℝ) ≤ F+ENNReal.ofReal (((n*m:ℕ):ℝ)/t+2*(a:ℝ)) := by
  let e := tolerance n m η ε δ a
  have epos : 0<e := tolerance_pos di ap
  let t := (floorBound n m δ:ℝ)
  let u := (baseCost n m η ε δ:ℝ)
  let F := adaptationProfile n m yp ep dp di ap
  let R := competitive n m (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
  have tp : 0<t := by dsimp [t]; exact_mod_cast floor_positive n m di
  have un : 0≤u := Nat.cast_nonneg _
  have ap' : 0<(a:ℝ) := by exact_mod_cast ap
  have small' : (a:ℝ)≤1 := by exact_mod_cast small
  have scale : (e:ℝ)=(a:ℝ)*t/(100*(1+u/t)) := by simp [e,tolerance,ratioCeiling,t,u]
  obtain ⟨epos',frac,tail⟩ := loss_ratios tp un ap' small' scale
  obtain ⟨cap,low,high⟩ := calibrated_bounds (n:=n) (m:=m) yp ep dp di epos
  change R≤ENNReal.ofReal (u/t) at cap
  change F≤R+ENNReal.ofReal (3*(e:ℝ)/t) at low
  have rf : R≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cap
  have ctl : F≤R+ENNReal.ofReal (3*(a:ℝ)) := low.trans (add_le_add_left (ENNReal.ofReal_le_ofReal frac) _)
  have ff : F≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨rf,ENNReal.ofReal_ne_top⟩) ctl
  let f := F.toReal+(a:ℝ)
  have ft : F<ENNReal.ofReal f := by
    rw [←ENNReal.ofReal_toReal ff]
    apply (ENNReal.ofReal_lt_ofReal_iff (show 0<f from add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg ap')).mpr
    exact lt_add_of_pos_right _ ap'
  obtain ⟨P,safe,bound⟩ := high f ft
  refine ⟨ff,rf,ctl,P,safe,?_⟩
  have cap' : F.toReal≤u/t+3*(a:ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_toReal ff,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ctl.trans (add_le_add_right cap _)
  have price := tail F.toReal cap'
  refine bound.trans ?_
  have fn : 0≤f := add_nonneg ENNReal.toReal_nonneg ap'.le
  change ENNReal.ofReal f+ENNReal.ofReal ((((n*m:ℕ):ℝ)+f*(5*(e:ℝ))+3*(e:ℝ))/t) ≤
    F+ENNReal.ofReal (((n*m:ℕ):ℝ)/t+2*(a:ℝ))
  rw [←ENNReal.ofReal_add fn (by positivity),←ENNReal.ofReal_toReal ff,
    ←ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change F.toReal+a+(((n*m:ℕ):ℝ)+(F.toReal+a)*(5*(e:ℝ))+3*(e:ℝ))/t≤_
  have ident : (((n*m:ℕ):ℝ)+(F.toReal+a)*(5*(e:ℝ))+3*(e:ℝ))/t =
      ((n*m:ℕ):ℝ)/t+((F.toReal+a)*5*(e:ℝ)+3*(e:ℝ))/t := by ring
  rw [ident]; linarith

omit [NeZero n] [NeZero m] [Nontrivial (Fin m)] in
private theorem scan_ratio_le (hn : 2≤n) (hm : 2≤m) (dp : δ≤1/2) :
    ((n*m:ℕ):ℝ)/(floorBound n m δ:ℝ)≤6*(min n m:ℕ) := by
  have d : (δ:ℝ)≤1/2 := by
    have p : (δ:ℝ)≤((1/2:ℚ):ℝ) := Rat.cast_le.mpr dp
    norm_num at p ⊢; exact p
  have h (k : ℕ) (p : 2≤k) : k≤3*(k/2) := by omega
  have cells : n*m = min n m*max n m := by
    rcases le_total n m with b|b <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,b,Nat.mul_comm]
  have big : max n m≤3*max (n/2) (m/2) := max_le
    ((h n hn).trans (Nat.mul_le_mul_left _ (le_max_left ..))) ((h m hm).trans (Nat.mul_le_mul_left _ (le_max_right ..)))
  have realBig : ((max n m:ℕ):ℝ)≤3*((max (n/2) (m/2):ℕ):ℝ) := by exact_mod_cast big
  have tiny : 0≤((min n m:ℕ):ℝ) := Nat.cast_nonneg _
  have middle : 0≤((max (n/2) (m/2):ℕ):ℝ) := Nat.cast_nonneg _
  have tp : 0<(floorBound n m δ:ℝ) := by exact_mod_cast floor_positive n m (lt_of_le_of_lt dp (by norm_num))
  apply (div_le_iff₀ tp).mpr
  rw [cells,Nat.cast_mul]
  have id : (floorBound n m δ:ℝ)=(1-(δ:ℝ))*((max (n/2) (m/2):ℕ):ℝ) := by simp [floorBound]
  rw [id]
  calc _ ≤ ((min n m:ℕ):ℝ)*(3*((max (n/2) (m/2):ℕ):ℝ)) := mul_le_mul_of_nonneg_left realBig tiny
       _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg tiny middle) (show 0≤1/2-(δ:ℝ) by linarith)]

/-- At confidence at least one half, the worst competitive ratio has the order of
the larger of the shorter side and the finite local profile. -/
theorem competitive_order_of_profile (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (di : δ≤1/2) :
    let F := adaptationProfile n m yp ep dp (lt_of_le_of_lt di (by norm_num)) (show 0<(1/100:ℚ) by norm_num)
    let R := competitive n m (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    let G := max ((min n m:ℕ):ℝ≥0∞) F
    G≤200000000*R ∧ R≤8*G := by
  have hn : 2≤n := Fin.nontrivial_iff_two_le.mp inferInstance
  have hm : 2≤m := Fin.nontrivial_iff_two_le.mp inferInstance
  have dp' : 0<(δ:ℝ) := by exact_mod_cast dp
  have di' : (δ:ℝ)<1 := by exact_mod_cast lt_of_le_of_lt di (by norm_num : (1/2:ℚ)<1)
  have ηp : 0<(η:ℝ) := by exact_mod_cast yp
  have cp : 0<sqNN (η:ℝ) := by change 0<(η:ℝ)^2; positivity
  have ep' : 0<(ε:ℝ) := by exact_mod_cast ep
  let a := (1/100:ℚ)
  have ap : 0<a := by norm_num [a]
  let F := adaptationProfile n m yp ep dp (lt_of_le_of_lt di (by norm_num)) ap
  let R := competitive n m (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
  let s := min n m
  let G := max (s:ℝ≥0∞) F
  obtain ⟨ff,rf,low,P,ok,cost⟩ := local_profile_characterization (n:=n) (m:=m) yp ep dp (lt_of_le_of_lt di (by norm_num)) ap (by norm_num [a])
  have first := HiddenSearch.competitive_discovery_all_confidences hn hm cp ep' dp' di'
  have one := HiddenSearch.one_le_competitive hn hm cp ep' dp' di'
  have lb : (s:ℝ≥0∞)≤200000000*R := by
    change ENNReal.ofReal ((s:ℝ)/200000000)≤R at first
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] at first
    simpa [mul_comm] using (ENNReal.div_le_iff (by norm_num) (by finiteness)).mp first
  have leF : F≤200000000*R := by
    have v : ENNReal.ofReal (3*(a:ℝ))≤1 := by norm_num [a,←ENNReal.ofReal_one]
    apply low.trans ((add_le_add_left (v.trans one) _).trans ?_)
    rw [←two_mul]; exact mul_le_mul_right' (by norm_num) _
  change max (s:ℝ≥0∞) F≤200000000*R ∧ R≤8*G
  refine ⟨max_le lb leF,?_⟩
  have add : ((n*m:ℕ):ℝ)/(floorBound n m δ:ℝ)+2*(a:ℝ)≤7*(s:ℝ) := by
    have p : (2:ℝ)≤s := by exact_mod_cast le_min hn hm
    have q : ((n*m:ℕ):ℝ)/(floorBound n m δ:ℝ)≤6*(s:ℝ) := scan_ratio_le hn hm di
    have aeq : 2*(a:ℝ)=1/50 := by norm_num [a]
    rw [aeq]; linarith
  have up := (competitive_le ok).trans cost
  have ag : ENNReal.ofReal (7*(s:ℝ))=7*(s:ℝ≥0∞) := by rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
  apply up.trans ((add_le_add_left (ENNReal.ofReal_le_ofReal add) _).trans ?_)
  rw [ag]
  exact (add_le_add (le_max_right ..) (mul_le_mul_left' (le_max_left ..) 7)).trans_eq (by ring)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile

