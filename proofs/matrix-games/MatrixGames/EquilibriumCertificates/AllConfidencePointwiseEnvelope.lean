import MatrixGames.EquilibriumCertificates.PayoffCubeLottery
import MatrixGames.EquilibriumCertificates.WeakConfidenceFlatMatrix

/-! # The worst pointwise optimum throughout the confidence range

The zero matrix attains the worst pointwise cost up to constants depending
only on the two dimensions. The theorem concerns the original adaptive
experiment with a positive sub-Gaussian variance proxy.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open Real MeasureTheory Set CommonAnswer
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m d : ℕ} [NeZero n] [NeZero m]

def confidenceProfile (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) : ℝ :=
  1-δ + (c:ℝ)/ε^2*(1-δ)^(((min n m-1:ℕ):ℝ)⁻¹)*log (1/δ)

private theorem calibrated_radius (d : ℕ) (hd : 0<d) {K a ε : ℝ} (hK : 0<K) (ha : 0<a)
    (small : (2*K)*a≤1) (he : 0<ε) :
    ∃ r : ℝ, ε≤r ∧ 2*a*(K*(r/ε)^(2*d))≤1 ∧
      1/r^2 = (2*K)^((d:ℝ)⁻¹)*a^((d:ℝ)⁻¹)/ε^2 := by
  let l := 2*d
  have lpos : 0<l := by dsimp [l]; omega
  let z := ((2*K)*a)^((l:ℝ)⁻¹)
  have zp : 0<z := Real.rpow_pos_of_pos (by positivity) _
  have zl : z≤1 := Real.rpow_le_one (by positivity) small (by positivity)
  have eqp : z^l=(2*K)*a := Real.rpow_inv_natCast_pow (by positivity) lpos.ne'
  have eq2 : z^2 = (2*K)^((d:ℝ)⁻¹)*a^((d:ℝ)⁻¹) := by
    rw [←Real.mul_rpow (by positivity) ha.le,←Real.rpow_natCast]
    dsimp [z]; rw [←Real.rpow_mul (by positivity)]
    congr 1; dsimp [l]; push_cast; field_simp
  refine ⟨ε/z,(le_div_iff₀ zp).mpr (mul_le_of_le_one_right he.le zl),?_,?_⟩
  · have rat : (ε/z)/ε=z⁻¹ := by field_simp; ring
    rw [rat,inv_pow,←div_eq_mul_inv,←mul_div_assoc,div_le_iff₀ (by positivity : 0<z^l)]
    rw [eqp]; ring_nf; rfl
  · rw [←eq2,div_pow]; field_simp

private theorem log_confidence {δ : ℝ} (hd : 0<δ) : 1-δ≤log (1/δ) := by
  rw [one_div,log_inv]; linarith [log_le_sub_one_of_pos hd]

private theorem rare_upper (A : Fin n→Fin m→ℝ) {K ε δ : ℝ} {c : ℝ≥0} (hK : 0<K)
    (he : 0<ε) (hc : 0<c) (hd : 0<δ) (hd' : δ<1)
    (s : 0<min n m-1) (small : 1-δ≤1/4) (smK : (2*K)*(1-δ)≤1)
    (list : ∀ r : ℝ, ε≤r → ∃ G : Finset (Answer n m),
      (G.card:ℝ)≤K*(r/ε)^(2*(min n m-1)) ∧
      ∀ B : Fin n→Fin m→ℝ, cube A r B → ∃ x∈G, Good B ε x.1 x.2) :
    let d := min n m-1
    let F := 8*log (32*(n:ℝ)*m)*(2*K)^((d:ℝ)⁻¹)
    pointwise A c ε δ ≤ ENNReal.ofReal ((8*(n:ℝ)*m*(1+F))*confidenceProfile n m c ε δ) := by
  let d := min n m-1
  let a := 1-δ
  let L := log (1/δ)
  let u := a^((d:ℝ)⁻¹)
  let logK := log (32*(n:ℝ)*m)
  let F := 8*logK*(2*K)^((d:ℝ)⁻¹)
  have ap : 0<a := sub_pos.mpr hd'
  have np : 1≤(n:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤n)
  have mp : 1≤(m:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤m)
  have logp : 0≤logK := log_nonneg (by nlinarith [mul_le_mul np mp zero_le_one (Nat.cast_nonneg n)])
  obtain ⟨r,large,size,scales⟩ := calibrated_radius d s hK ap smK he
  obtain ⟨G,card,cover⟩ := list r large
  have cost := CubeTest.lottery_cost A G (he.trans_le large) hc he ap small
    ((mul_le_mul_of_nonneg_left card (by positivity : 0≤2*a)).trans size) cover
  rw [show 1-a=δ by dsimp [a]; ring] at cost
  apply cost.trans
  apply ENNReal.ofReal_le_ofReal
  let b := (c:ℝ)/ε^2
  let v := b*u*L
  have al : a≤L := log_confidence hd
  have un : 0≤u := Real.rpow_nonneg ap.le _
  have bn : 0≤b := by dsimp [b]; positivity
  have vn : 0≤v := mul_nonneg (mul_nonneg bn un) (ap.le.trans al)
  have fn : 0≤F := by dsimp [F]; positivity
  have ceiling := (Nat.ceil_lt_add_one (show 0≤8*(c:ℝ)*logK/r^2 by positivity)).le
  have hh : 8*(c:ℝ)*logK/r^2 = F*b*u := by
    change _ = 8*logK*(2*K)^((d:ℝ)⁻¹)*((c:ℝ)/ε^2)*a^((d:ℝ)⁻¹)
    calc _ = (8*(c:ℝ)*logK)*(1/r^2) := by ring
         _ = _ := by rw [scales]; ring
  change 8*a*(n:ℝ)*m*(CubeTest.batch n m r c:ℝ) ≤ (8*(n:ℝ)*m*(1+F))*(a+v)
  have step : a*(CubeTest.batch n m r c:ℝ)≤(1+F)*(a+v) := calc
    _ ≤ a*(F*b*u+1) := mul_le_mul_of_nonneg_left (ceiling.trans_eq (by rw [hh])) ap.le
    _ ≤ a+F*v := by dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_left al (mul_nonneg fn (mul_nonneg bn un))]
    _ ≤ _ := by nlinarith only [vn,mul_nonneg fn ap.le]
  nlinarith only [mul_le_mul_of_nonneg_left step (by positivity : 0≤8*(n:ℝ)*m)]

private theorem ordinary_upper (A : Fin n→Fin m→ℝ) {ε δ h : ℝ} {c : ℝ≥0} (hp : 0<h)
    (he : 0<ε) (hc : 0<c) (hd : 0<δ) (hd' : δ<1) (cutoff : h≤1-δ)
    (s : 0<min n m-1) :
    let g := (1+log (2*(n:ℝ)*m)/h)/h
    pointwise A c ε δ ≤ ENNReal.ofReal (((n:ℝ)*m*(1/h+8*g))*confidenceProfile n m c ε δ) := by
  let a := 1-δ
  let L := log (1/δ)
  let d := min n m-1
  let u := a^((d:ℝ)⁻¹)
  let b := (c:ℝ)/ε^2
  let f := log (2*(n:ℝ)*m)
  let g := (1+f/h)/h
  have np : 1≤(n:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤n)
  have mp : 1≤(m:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤m)
  have nm : 1≤(n:ℝ)*m := one_le_mul_of_one_le_of_one_le np mp
  have fp : 0≤f := log_nonneg (by nlinarith only [nm])
  have ap : 0<a := sub_pos.mpr hd'
  have lp : a≤L := log_confidence hd
  have au : a≤u := Real.self_le_rpow_of_le_one ap.le (by dsimp [a]; linarith)
    ((inv_le_one₀ (by exact_mod_cast s : 0<(d:ℝ))).mpr (by exact_mod_cast (show 1≤d from s)))
  have lbound : f+L ≤ g*(u*L) := by
    have hl : h≤L := cutoff.trans lp
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0≤f/h by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (cutoff.trans au) (show 0≤g by dsimp [g]; positivity)
    have fix : f/h*h=f := div_mul_cancel₀ _ hp.ne'
    have fix' : g*h=1+f/h := div_mul_cancel₀ _ hp.ne'
    rw [fix] at h₁; rw [fix'] at h₂
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (ap.le.trans lp)]
  have logeq : log (2*(n:ℝ)*m/δ)=f+L := by
    dsimp [f,L]; rw [log_div (by positivity : 2*(n:ℝ)*m≠0) hd.ne',one_div,log_inv,sub_eq_add_neg]
  let W := 8*(c:ℝ)*log (2*(n:ℝ)*m/δ)/ε^2
  have pos : 0<W := by
    dsimp [W]; rw [logeq]; exact div_pos (mul_pos (by positivity) (add_pos_of_nonneg_of_pos fp (ap.trans_le lp))) (sq_pos_of_pos he)
  let k := ⌈W⌉₊
  have hk : 0<k := Nat.ceil_pos.mpr pos
  have budget := (div_le_iff₀ (sq_pos_of_pos he)).mp (Nat.le_ceil W)
  apply (pointwise_le_sweep A hk he hd hc budget).trans
  rw [←ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have bn : 0≤b := by dsimp [b]; positivity
  have un : 0≤u := ap.le.trans au
  have vn : 0≤b*u*L := mul_nonneg (mul_nonneg bn un) (ap.le.trans lp)
  have gn : 0≤g := by dsimp [g]; positivity
  have eqw : W=8*b*(f+L) := by dsimp [W,b]; rw [logeq]; ring
  have first : 1≤1/h*a := by rw [one_div,inv_mul_eq_div,one_le_div hp]; exact cutoff
  have count : (k:ℝ)≤(1/h+8*g)*(a+b*u*L) := by
    change (⌈W⌉₊:ℝ)≤_
    have ub : (⌈W⌉₊:ℝ) ≤ 8*b*(f+L)+1 := (Nat.ceil_lt_add_one pos.le).le.trans_eq (by rw [eqw])
    calc _ ≤ 8*b*(g*(u*L))+(1/h)*a := ub.trans (add_le_add
           (mul_le_mul_of_nonneg_left lbound (show 0≤8*b by positivity)) first)
         _ = 1/h*a+(8*g)*(b*u*L) := by ring
         _ ≤ 1/h*(a+b*u*L)+(8*g)*(a+b*u*L) := add_le_add
           (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
         _ = _ := by ring
  push_cast
  change (n:ℝ)*m*k ≤ ((n:ℝ)*m*(1/h+8*g))*(a+b*u*L)
  nlinarith only [mul_le_mul_of_nonneg_left count (show 0≤(n:ℝ)*m by positivity)]

variable [Nontrivial (Fin n)] [Nontrivial (Fin m)]

/-- A dimension-dependent constant works for every center, variance proxy,
tolerance and confidence, in the original adaptive pointwise optimum. -/
theorem all_confidence_pointwise_upper (n m : ℕ) [NeZero n] [NeZero m]
    [Nontrivial (Fin n)] [Nontrivial (Fin m)] :
    ∃ C : ℝ, 0<C ∧ ∀ (A : Fin n→Fin m→ℝ) (c : ℝ≥0) (ε δ : ℝ),
      0<c → 0<ε → 0<δ → δ<1 → pointwise A c ε δ ≤ ENNReal.ofReal (C*confidenceProfile n m c ε δ) := by
  obtain ⟨K,hK,lists⟩ := CubeCover.polynomial_equilibrium_list n m
  let h := min (1/4:ℝ) (1/(2*K))
  have hp : 0<h := lt_min (by norm_num) (by positivity)
  let d := min n m-1
  have nn : 2≤n := Fin.nontrivial_iff_two_le.mp inferInstance
  have mm : 2≤m := Fin.nontrivial_iff_two_le.mp inferInstance
  have s : 0<d := by dsimp [d]; omega
  let C := 8*(n:ℝ)*m*(1+8*log (32*(n:ℝ)*m)*(2*K)^((d:ℝ)⁻¹))
  let D := (n:ℝ)*m*(1/h+8*((1+log (2*(n:ℝ)*m)/h)/h))
  refine ⟨1+max |C| |D|,by linarith [le_max_left |C| |D|,abs_nonneg C],?_⟩
  intro A c ε δ hc he hd hd'
  have pn : 0≤confidenceProfile n m c ε δ := by
    unfold confidenceProfile
    have a := sub_pos.mpr hd'; have logn := a.le.trans (log_confidence hd)
    positivity
  have factor (x : ℝ) (le : x≤max |C| |D|) : ENNReal.ofReal (x*confidenceProfile n m c ε δ) ≤
      ENNReal.ofReal ((1+max |C| |D|)*confidenceProfile n m c ε δ) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) pn)
  rcases le_total (1-δ) h with little|large
  · have cut := (le_div_iff₀ (show 0<2*K by positivity)).mp (little.trans (min_le_right _ _))
    exact (rare_upper A hK he hc hd hd' s (little.trans (min_le_left _ _)) (by linarith)
      (fun r hr => lists A r ε he hr)).trans (factor C ((le_abs_self _).trans (le_max_left _ _)))
  · exact (ordinary_upper A hp he hc hd hd' large s).trans (factor D ((le_abs_self _).trans (le_max_right _ _)))

/-- The flat matrix, worst pointwise optimum, and confidence profile are
equivalent up to constants fixed by the rectangular dimensions alone. -/
theorem worst_pointwise_all_confidences (n m : ℕ) [NeZero n] [NeZero m]
    [Nontrivial (Fin n)] [Nontrivial (Fin m)] :
    ∃ c₀ C₀ : ℝ, 0<c₀ ∧ 0<C₀ ∧ ∀ (c : ℝ≥0) (ε δ : ℝ), 0<c → 0<ε → 0<δ → δ<1 →
      ENNReal.ofReal (confidenceProfile n m c ε δ) ≤ ENNReal.ofReal c₀*pointwise (0:Fin n→Fin m→ℝ) c ε δ ∧
      pointwise (0:Fin n→Fin m→ℝ) c ε δ ≤ worstPointwise n m c ε δ ∧
      worstPointwise n m c ε δ ≤ ENNReal.ofReal (C₀*confidenceProfile n m c ε δ) := by
  obtain ⟨C,hC,upper⟩ := all_confidence_pointwise_upper n m
  let d := min n m-1
  let K := 1310720*(d+1:ℝ)^6
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨1+8*extractionConstant+K,C,by linarith [extractionConstant_pos],hC,?_⟩
  intro c ε δ hc he hd hd'
  have l := all_confidence_flat_lower (n:=n) (m:=m) hc he hd hd'
  have a := sub_pos.mpr hd'
  have logn := a.le.trans (log_confidence hd)
  have sn : 0≤(c:ℝ)/ε^2*(1-δ)^((d:ℝ)⁻¹)*log (1/δ) := by positivity
  have cn : 0≤1+8*extractionConstant := by linarith [extractionConstant_pos]
  refine ⟨?_,pointwise_le_worst _ _ _ _,iSup_le fun A => upper A c ε δ hc he hd hd'⟩
  rw [confidenceProfile,ENNReal.ofReal_add a.le sn,ENNReal.ofReal_add cn kp.le,
    ENNReal.ofReal_add zero_le_one (by linarith [extractionConstant_pos]),ENNReal.ofReal_mul (by norm_num : 0≤(8:ℝ))]
  simpa [K,d] using l

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

