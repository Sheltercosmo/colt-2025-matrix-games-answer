import MatrixGames.EquilibriumCertificates.SharpAlternativeCover
import MatrixGames.EquilibriumCertificates.FiniteHorizonDesignLowerBound
import MatrixGames.EquilibriumCertificates.DesignScaleEquivariance
import MatrixGames.EquilibriumCertificates.GaussianExtractionEvent

/-! # From fixed-horizon change of measure to expected query complexity

A finite list of alternatives gives a uniform bound on early stopping. The
number of alternatives is fixed before the confidence level and the rule are
chosen. Choosing a horizon linear in log confidence makes both likelihood
tails vanish uniformly, so the operational pointwise infimum inherits the
same lower asymptotic slope. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {n m : ℕ}

def earlyReturn (P : Rule n m) (t : ℕ) : Set (Tape n m) := {ω | ∃ u, u≤t ∧ firstStop P u ω}

private theorem early_meas (P : Rule n m) (t : ℕ) : MeasurableSet (earlyReturn P t) := by
  have eq : earlyReturn P t={ω | ∃ u : Fin (t+1),firstStop P u ω} := by
    ext ω; constructor
    · rintro ⟨u,h,s⟩; exact ⟨⟨u,Nat.lt_succ_of_le h⟩,s⟩
    · rintro ⟨u,s⟩; exact ⟨u,Nat.le_of_lt_succ u.isLt,s⟩
  rw [eq,Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro u
  change MeasurableSet ({ω | stops P u ω} ∩ {ω | ∀ j : Fin u, ¬stops P j ω})
  apply (stops_measurable P u).inter
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => (stops_measurable P j).compl

theorem early_expected (P : Rule n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0}
    (E : CellLaws A c) (t : ℕ) {d : ℝ} (hd : 0≤d)
    (prob : law E (earlyReturn P t) ≤ ENNReal.ofReal d) :
    ENNReal.ofReal ((t:ℝ)*(1-d)) ≤ expected P E := by
  classical
  let L := (earlyReturn P t)ᶜ
  have sub : L ⊆ {ω | (t:ℝ≥0∞) ≤ count P ω} := by
    intro ω late
    have no (s : ℕ) (hs : s≤t) : ¬stops P s ω := by
      intro stop
      let ex : ∃ s,stops P s ω := ⟨s,stop⟩
      exact late ⟨Nat.find ex,(Nat.find_min' ex stop).trans hs,Nat.find_spec ex,
        fun j => Nat.find_min ex j.isLt⟩
    unfold count
    apply le_trans _ (ENNReal.sum_le_tsum (Finset.range t))
    have eq j (hj : j∈Finset.range t) : ∀ u : Fin (j+1), ¬stops P u ω :=
      fun u => no u ((Nat.le_of_lt_succ u.isLt).trans (Finset.mem_range.mp hj).le)
    rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun j hj => if_pos (eq j hj))]
    simp
  have lower : ENNReal.ofReal (1-d) ≤ law E L := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top prob
    rw [ENNReal.toReal_ofReal hd,←measureReal_def] at hh
    have eq := measureReal_add_measureReal_compl (μ:=law E) (early_meas P t)
    rw [measureReal_univ_eq_one] at eq
    rw [←ENNReal.ofReal_toReal (measure_ne_top (law E) L)]
    apply ENNReal.ofReal_le_ofReal
    change 1-d ≤ (law E).real (earlyReturn P t)ᶜ
    linarith
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg t),ENNReal.ofReal_natCast]
  exact (mul_le_mul_left' (lower.trans (measure_mono sub)) _).trans
    (mul_meas_ge_le_lintegral (measurable_count P) _)

def earlyComparison (A : Fin n → Fin m → ℝ) (ε g : ℝ) :=
  ∃ N : ℕ, ∀ δ (P : Rule n m), globallyCorrect P 1 ε δ → ∀ t : ℕ, 0<t → ∀ s a : ℝ, 0≤a →
    law (gaussianCells A) (earlyReturn P t) ≤ ENNReal.ofReal δ + N *
      (ENNReal.ofReal (exp ((t:ℝ)/g+s))*ENNReal.ofReal δ + ENNReal.ofReal (exp (a^2*((t:ℝ)/g)-a*s)))

private theorem exp_decay {d : ℝ} (hd : 0<d) : Tendsto (fun L : ℝ => exp (-d*L)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hd)).mpr tendsto_id)

theorem eventual_lower_of_comparison (A : Fin n → Fin m → ℝ) {ε h g : ℝ}
    (hh : 0<h) (hg : h<g) (cmp : earlyComparison A ε g) :
    ∀ᶠ L : ℝ in atTop, ENNReal.ofReal (h*L) ≤ pointwise A 1 ε (exp (-L)) := by
  obtain ⟨N,test⟩ := cmp
  let b := (h+g)/2
  let u := (h+b)/2
  have bg : b<g := by dsimp [b]; linarith
  have ub : u<b := by dsimp [u,b]; linarith
  have hu : h<u := by dsimp [u,b]; linarith
  have up : 0<u := hh.trans hu
  have bp : 0<b := up.trans ub
  have gp : 0<g := hh.trans hg
  let k := (1-b/g)/2
  have kp : 0<k := by dsimp [k]; have := (div_lt_one gp).mpr bg; linarith
  let a := k/2
  have ap : 0<a := half_pos kp
  let d := 1-h/u
  have dp : 0<d := sub_pos.mpr ((div_lt_one up).mpr hu)
  have dlt : d<1 := sub_lt_self _ (div_pos hh up)
  let eL := fun L : ℝ => exp (-L)+(N:ℝ)*(exp (-k*L)+exp (-(a^2)*L))
  have decay : Tendsto eL atTop (𝓝 0) := by
    have e0 : Tendsto (fun L : ℝ => exp (-L)) atTop (𝓝 0) := by simpa using exp_decay zero_lt_one
    simpa only [mul_zero,add_zero] using e0.add ((exp_decay kp).add (exp_decay (sq_pos_of_pos ap)) |>.const_mul (N:ℝ))
  filter_upwards [eventually_ge_atTop (1/(b-u)),eventually_gt_atTop 0,decay.eventually_lt_const dp] with L grow Lp tiny
  let t := ⌊b*L⌋₊
  have tf : (t:ℝ)≤b*L := Nat.floor_le (mul_nonneg bp.le Lp.le)
  have ut : u*L ≤ (t:ℝ) := by
    have gap := (div_le_iff₀ (sub_pos.mpr ub)).mp grow
    have := Nat.lt_floor_add_one (b*L)
    change u*L≤ (⌊b*L⌋₊:ℝ)
    nlinarith
  have tp : 0<t := by exact_mod_cast (mul_pos up Lp).trans_le ut
  have tg : (t:ℝ)/g ≤ b/g*L := by
    apply (div_le_iff₀ gp).mpr
    convert tf using 1; field_simp
  have bg1 : b/g≤1 := (div_le_one gp).mpr bg.le
  have tl : (t:ℝ)/g≤L := tg.trans ((mul_le_mul_of_nonneg_right bg1 Lp.le).trans_eq (one_mul _))
  have cut1 : exp ((t:ℝ)/g+k*L)*exp (-L) ≤ exp (-k*L) := by
    rw [←exp_add]
    apply exp_le_exp.mpr
    dsimp [k] at *
    linarith
  have cut2 : exp (a^2*((t:ℝ)/g)-a*(k*L)) ≤ exp (-(a^2)*L) := by
    apply exp_le_exp.mpr
    calc
      _ ≤ a^2*L-a*(k*L) := sub_le_sub_right (mul_le_mul_of_nonneg_left tl (sq_nonneg _)) _
      _ = _ := by dsimp [a]; ring
  apply le_iInf
  intro P
  apply le_trans _ (le_iSup (fun E : CellLaws A 1 => expected P.val E) (gaussianCells A))
  have prob := test (exp (-L)) P.val P.property t tp (k*L) a ap.le
  have upper : law (gaussianCells A) (earlyReturn P.val t) ≤ ENNReal.ofReal d := by
    apply prob.trans
    have NN : (N:ℝ≥0∞)=ENNReal.ofReal (N:ℝ) := by simp
    rw [NN,←ENNReal.ofReal_mul (exp_nonneg _),←ENNReal.ofReal_add (by positivity) (exp_nonneg _),
      ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_add (exp_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ tiny.le
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add cut1 cut2) (Nat.cast_nonneg N)) _
  apply le_trans _ (early_expected _ _ _ dp.le upper)
  apply ENNReal.ofReal_le_ofReal
  have eq : (u*L)*(1-d)=h*L := by dsimp [d]; field_simp; ring
  exact eq ▸ mul_le_mul_of_nonneg_right ut (sub_nonneg.mpr dlt.le)

theorem sharp_unit_expected_lower_exp [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε h : ℝ}
    (he : 0<ε) (hh : 0<h) (cost : ENNReal.ofReal h<designCharacteristic A ε 1) :
    ∀ᶠ L : ℝ in atTop, ENNReal.ofReal (h*L) ≤ pointwise A 1 ε (exp (-L)) := by
  have finite := characteristic_ne_top A he 1
  have hc := (ENNReal.ofReal_lt_iff_lt_toReal hh.le finite).mp cost
  obtain ⟨g,hg,gh⟩ := exists_between hc
  obtain ⟨z,hz,zh⟩ := exists_between gh
  have zp := hh.trans (hg.trans hz)
  exact eventual_lower_of_comparison A hh hg
    (unit_early_probability A (hh.trans hg) hz ((ENNReal.ofReal_lt_iff_lt_toReal zp.le finite).mpr zh))

theorem sharp_expected_lower_exp [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε h : ℝ}
    {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hh : 0<h) (cost : ENNReal.ofReal h<designCharacteristic A ε (sqrt c)) :
    ∀ᶠ L : ℝ in atTop, ENNReal.ofReal (h*L) ≤ pointwise A c ε (exp (-L)) := by
  have p : 0<sqrt c := sqrt_pos.mpr (by exact_mod_cast hc)
  rw [←characteristic_normalize A hc ε] at cost
  filter_upwards [sharp_unit_expected_lower_exp (normalizedBoard A c) (div_pos he p) hh cost] with L lower
  rwa [pointwise_normalize A hc] at lower

theorem sharp_expected_lower_confidence [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε h : ℝ}
    {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hh : 0<h) (cost : ENNReal.ofReal h<designCharacteristic A ε (sqrt c)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ENNReal.ofReal (h*log (1/δ)) ≤ pointwise A c ε δ := by
  have go : Tendsto (fun δ : ℝ => log (1/δ)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [go.eventually (sharp_expected_lower_exp A hc he hh cost),
    self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ lower hδ
  change 0<δ at hδ
  have eq : exp (-log (1/δ))=δ := by rw [exp_neg,exp_log (by positivity)]; simp
  rwa [eq] at lower

/-- Every interior slope is a simultaneous lower bound on the normalized
operational cost for all sufficiently small admissible failure probabilities. -/
theorem sharp_expected_lower_ratio [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε h : ℝ}
    {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hh : 0<h) (cost : h < (designCharacteristic A ε (sqrt c)).toReal) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, h ≤ (pointwise A c ε δ).toReal/log (1/δ) := by
  have hh' := (ENNReal.ofReal_lt_iff_lt_toReal hh.le (characteristic_ne_top A he _)).mpr cost
  filter_upwards [sharp_expected_lower_confidence A hc he hh hh',
    self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
    (eventually_lt_nhds (show (0:ℝ)<1/10 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ))≤_)] with δ lower dp small
  change 0<δ at dp
  have upper := NamedFamily.pointwise_named_upper (selectedStrict A he) he hc dp (by linarith)
  have finite : pointwise A c ε δ≠⊤ := ne_top_of_le_ne_top (by unfold precision; finiteness) upper
  have alp : 0<log (1/δ) := log_pos ((lt_div_iff₀ dp).mpr (by linarith))
  apply (le_div_iff₀ alp).mpr
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hh.le alp.le)] using ENNReal.toReal_mono finite lower

theorem sharp_expected_lower_strict [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε h : ℝ}
    {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (cost : h < (designCharacteristic A ε (sqrt c)).toReal) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, h < (pointwise A c ε δ).toReal/log (1/δ) := by
  by_cases neg : h<0
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ))≤_)] with δ pos small
    change 0<δ at pos
    exact neg.trans_le (div_nonneg ENNReal.toReal_nonneg
      (log_nonneg ((le_div_iff₀ pos).mpr (by linarith))))
  · obtain ⟨b,hb,bc⟩ := exists_between cost
    filter_upwards [sharp_expected_lower_ratio A hc he ((le_of_not_gt neg).trans_lt hb) bc] with δ bd
    exact hb.trans_le bd

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
