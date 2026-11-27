import MatrixGames.EquilibriumCertificates.SharedDesignPilot
import MatrixGames.EquilibriumCertificates.SharpDesignTime

/-! # Sharp upper coefficient of the pointwise query count

One pilot shares its observations across every deviation test. Invalid reports
have a single witnessing deviation. At the named matrix the probability of
needing the independent fallback tends to zero exponentially. -/
open EquilibriumCertificates
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open SharpPilot MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

private theorem exp_decay_upper {d : ℝ} (hd : 0<d) :
    Tendsto (fun L : ℝ => exp (-d*L)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hd)).mpr tendsto_id)

set_option maxHeartbeats 1600000 in
/-- Every feasible design obtains its sharp leading coefficient. -/
theorem eventual_upper_of_design {A : Fin n → Fin m → ℝ} {ε : ℝ} {c : ℝ≥0}
    (he : 0<ε) (hc : 0<c) (x : StrictAnswer A ε) (w : Cell n m → ℝ)
    (wt : ∀ i, 0<w i) (hn : ∑ i,w i=1) {V U : ℝ} (vp : 0<V)
    (bound : ∀ j, designVariance w (normalizedDeviation x j) ≤ V)
    (larger : 2*(c:ℝ)*V<U) :
    ∀ᶠ L : ℝ in atTop, pointwise A c ε (exp (-L)) ≤ ENNReal.ofReal (U*L) := by
  let v := 2*(c:ℝ)*V
  have vpos : 0<v := by dsimp [v]; positivity
  let a := (v+U)/2
  have va : v<a := by change v<U at larger; dsimp [a]; linarith
  have au : a<U := by change v<U at larger; dsimp [a]; linarith
  have ap := vpos.trans va
  let h := (a-v)/(4*a)
  have hp : 0<h := div_pos (sub_pos.mpr va) (by positivity)
  have h1 : h<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha : h*(4*a)=a-v := div_mul_cancel₀ _ (by positivity)
  let r := (1-h)^2*a/v
  have r1 : 1<r := (one_lt_div vpos).mpr (by nlinarith [mul_nonneg ap.le (sq_nonneg h)])
  let d := (h/2)^2*a/v
  have dp : 0<d := by dsimp [d]; positivity
  let N : ℝ := (n*m:ℕ)
  have N1 : 1≤N := by dsimp [N]; exact_mod_cast Nat.mul_pos (NeZero.pos n) (NeZero.pos m)
  have Np : 0<N := by linarith
  let z := log (4*N)
  have zp : 0≤z := log_nonneg (by linarith)
  let D := a+N+8*(c:ℝ)*(1+z)/ε^2
  have roundPos : 0≤8*(c:ℝ)*(1+z)/ε^2 := by positivity
  have Dp : 0<D := by dsimp [D]; positivity
  let K := 2*N*(D+1)*(((n:ℝ)+m)*2)
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
  have Kp : 0<K := by dsimp [K]; positivity
  have decay := (exp_decay_upper dp).eventually_lt_const (div_pos (half_pos (sub_pos.mpr au)) Kp)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (log 4/(r-1)),
    eventually_ge_atTop (2*N/(U-a)),decay] with L L1 failScale rounding tiny
  have Lp : 0<L := by linarith
  let t := a*L
  have tp : 0<t := mul_pos ap Lp
  let β := exp (-L)/2
  have βp : 0<β := half_pos (exp_pos _)
  let k := ⌈D*L⌉₊
  have kp : 0<k := Nat.ceil_pos.mpr (mul_pos Dp Lp)
  have kle : D*L≤(k:ℝ) := Nat.le_ceil _
  have kub : (k:ℝ)≤(D+1)*L := by
    have := Nat.ceil_lt_add_one (mul_pos Dp Lp).le
    change (⌈D*L⌉₊:ℝ)≤_; nlinarith
  have sze := size_le w wt hn tp
  have Mle : size w t ≤ k := by
    have nn : N≤N*L := by nlinarith
    have dd : (a+N)*L ≤ D*L := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) Lp.le
    have realLe : (size w t:ℝ)≤k := sze.trans (by change a*L+N≤_; nlinarith)
    exact_mod_cast realLe
  have ms : size w t ≤ sweepLength n m k := by
    rw [sweepLength_eq]; exact Mle.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)))
  have logeq : log (2*(n:ℝ)*m/β)=z+L := by
    have eq : 2*(n:ℝ)*m/β=(4*N)*exp L := by
      dsimp [β,N]; push_cast; rw [Real.exp_neg]; field_simp; ring
    rw [eq,Real.log_mul (by positivity) (exp_pos _).ne',Real.log_exp]
  have budget : 8*(c:ℝ)*log (2*n*m/β) ≤ (k:ℝ)*ε^2 := by
    rw [logeq]
    have h1' : (8*(c:ℝ)*(1+z)/ε^2)*L≤(k:ℝ) :=
      (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) Lp.le).trans kle
    have h2 := (div_le_iff₀ (sq_pos_of_pos he)).mp
      (show (8*(c:ℝ)*(1+z)*L)/ε^2≤(k:ℝ) from by convert h1' using 1; ring)
    exact (mul_le_mul_of_nonneg_left (show z+L ≤ (1+z)*L by nlinarith) (by positivity : 0≤8*(c:ℝ))).trans (by linarith [h2])
  have fail : 2*exp (-((1-h)^2)*t/(2*c*V)) ≤ β := by
    have eq : -((1-h)^2)*t/(2*c*V) = -r*L := by dsimp [r,v,t]; ring
    have g := (div_le_iff₀ (sub_pos.mpr r1)).mp failScale
    have e : exp (-r*L) ≤ exp (-L)/4 := by
      rw [←Real.exp_log (show (0:ℝ)<4 by norm_num),←Real.exp_sub]
      apply exp_le_exp.mpr
      nlinarith only [g]
    rw [eq]; dsimp [β]; linarith
  let ρ := (((n:ℝ)+m)*2)*exp (-d*L)
  have req : -((h/2)^2)*t/(2*c*V) = -d*L := by dsimp [d,v,t]; ring
  have H := pointwise_le_pilot (A:=A) he hc βp.le βp (size w t) (visit w t) (x.p,x.q)
    (test x w t h) (test_measurable x w t h) k kp ms budget
    (fun B E bad => (false_accept x he w wt tp vp bound h1 hc E bad).trans (ENNReal.ofReal_le_ofReal fail))
    (ρ:=ENNReal.ofReal ρ) (fun E => by simpa only [ρ,←req] using named_reject x w wt tp vp bound hp hc E)
  have eqβ : β+β=exp (-L) := by dsimp [β]; ring
  rw [eqβ,sweepLength_eq] at H
  have rc : 0≤ρ := by dsimp [ρ]; positivity
  have rr : (size w t:ℝ≥0∞)+2*(↑(n*m*k):ℝ≥0∞)*ENNReal.ofReal ρ =
      ENNReal.ofReal ((size w t:ℝ)+2*(n*m*k:ℕ)*ρ) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (p:=2*(↑(n*m*k):ℝ)) (q:=ρ) (by positivity),
      ENNReal.ofReal_mul (q:=(↑(n*m*k):ℝ)) (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_natCast (size w t), ENNReal.ofReal_natCast (n*m*k), ENNReal.ofReal_ofNat]
  apply (H.trans_eq rr).trans (ENNReal.ofReal_le_ofReal ?_)
  have kr : 2*N*(k:ℝ)*ρ ≤ (K*exp (-d*L))*L := by
    calc
      _ ≤ 2*N*((D+1)*L)*ρ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kub (by positivity)) rc
      _ = _ := by dsimp [K,ρ]; ring
  have lim := (lt_div_iff₀ Kp).mp tiny
  have rnd := (div_le_iff₀ (sub_pos.mpr au)).mp rounding
  have rhoSmall : K*exp (-d*L)<(U-a)/2 := by
    linarith
  have extra := mul_le_mul_of_nonneg_right rhoSmall.le Lp.le
  change (size w t:ℝ) + 2*(↑(n*m*k):ℝ)*ρ ≤ U*L
  rw [Nat.cast_mul (n*m) k]
  change (size w t:ℝ) + 2*(N*k)*ρ ≤ U*L
  change (size w t:ℝ) ≤ a*L+N at sze
  nlinarith only [sze,rnd,kr,extra]

/-- The upper bound optimizes jointly over all strict recommendations and designs.
The named-board risk is uniform over the entire sub-Gaussian family. -/
theorem eventual_upper_of_characteristic {A : Fin n → Fin m → ℝ} {ε U : ℝ} {c : ℝ≥0}
    (he : 0<ε) (hc : 0<c)
    (hu : designCharacteristic A ε (Real.sqrt (c:ℝ)) < ENNReal.ofReal U) :
    ∀ᶠ L : ℝ in atTop, pointwise A c ε (exp (-L)) ≤ ENNReal.ofReal (U*L) := by
  have up : 0<U := ENNReal.ofReal_pos.mp (zero_le _ |>.trans_lt hu)
  obtain ⟨x,hx⟩ := iInf_lt_iff.mp hu
  change ENNReal.ofReal (2*(Real.sqrt (c:ℝ))^2*sInf (achievableBounds (normalizedDeviation x))) <
    ENNReal.ofReal U at hx
  have sqc : (Real.sqrt (c:ℝ))^2=(c:ℝ) := Real.sq_sqrt (show 0≤(c:ℝ) from c.2)
  rw [sqc,ENNReal.ofReal_lt_ofReal_iff up] at hx
  have cp : 0<2*(c:ℝ) := by positivity
  obtain ⟨w0,wp,ws,wb⟩ := exists_positive_design (normalizedDeviation x) zero_lt_one
  have ns : (achievableBounds (normalizedDeviation x)).Nonempty := ⟨_,w0,wp,ws,wb⟩
  have small : sInf (achievableBounds (normalizedDeviation x))< U/(2*c) := (lt_div_iff₀ cp).mpr (by linarith)
  obtain ⟨b,⟨w,wt,hn,bnd⟩,blt⟩ := exists_lt_of_csInf_lt ns small
  have bp : max 0 b < U/(2*c) := max_lt (div_pos up cp) blt
  obtain ⟨V,hb,hh⟩ := exists_between bp
  exact eventual_upper_of_design he hc x w wt hn ((le_max_left _ _).trans_lt hb)
    (fun j => (bnd j).trans ((le_max_right _ _).trans hb.le)) (by linarith [(lt_div_iff₀ cp).mp hh])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

