import MatrixGames.BoundedAtomlessPerturbations

/-! Dimension-uniform tail and shape estimates for the smoothed triangular array,
derived from exclusions on the original iid board. -/
namespace GameUniqueness.SmoothedValueShape
open MeasureTheory ProbabilityTheory Set Filter Real ActualSupport ActualDeletion Selector
  FeasibleShape BoundedSmoothing ValueFromShape Residual ScoreInversion QuantitativeShape
open scoped BigOperators Topology ENNReal

private theorem winning_score_for (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ) :
    ∃ κ>0, ∃ η>0, ∀ᶠ n : ℕ in atTop, let N := n+1; let ν := smooth μ (A.amplitude N)
      ∀ z : Flat N N, ∀ t : ℝ, 4≤t → t≤sqrt N → t < |scaledValue z| →
      (0<scaledValue z → Close (p (readBoard z)) η) →
      (scaledValue z<0 → Close (q (readBoard z)) η) → κ*t ≤ |diffScore ν z| := by
  obtain ⟨k,hk,η,hη,M,gain⟩ := ModerateShape.uniform_increment μ sym h₂ hV
  refine ⟨k/8,by positivity,η,hη,?_⟩
  filter_upwards [eventually_ge_atTop M,A.small.eventually_le_const zero_lt_one] with n nM small
  let N := n+1
  let ν := smooth μ (A.amplitude N)
  let d := (N:ℝ)*A.amplitude N
  have hn : 0<N := Nat.succ_pos _
  have sy := symmetric μ sym (A.amplitude N)
  change d≤1 at small
  dsimp only
  intro z t ht hb hv hp hq
  have ht' : 0<t := by linarith
  have up (w : Fin N → ℝ) : 0≤centeredPass ν w t :=
    (ModerateShape.centered_signs ν sy hn w t ht').1.trans (pass_mono ν w ht'.le)
  have down (w : Fin N → ℝ) (hw : IsStrategy w) (h : Close w η) : centeredPass ν w (-t) ≤ -(k/8*t) := by
    have raw := ModerateShape.positive_steps μ w hk (t := t/4) (by linarith)
      (ModerateShape.centered_signs μ sym hn w t ht').1
      (fun x hx hx' => gain N (by dsimp [N]; omega) w h x hx (hx'.trans (by linarith)))
    have sm := (pass_sandwich μ hn w hw (A.pos hn).le (t/2)).1
    have mon := pass_mono μ w (show t/4 ≤ t/2 - d by linarith)
    have ref := pass_reflect ν sy hn w ht'
    change centeredPass μ w (t/2-d) ≤ centeredPass ν w (t/2) at sm
    linarith only [ref,sm,mon,raw]
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have opt := optimal (readBoard z)
  rw [diff_eq_threshold ν hn]
  rcases lt_abs.mp hv with a | a
  · have b := threshold_mono ν z a.le
    have d1 := down _ opt.1.1 (hp (by linarith))
    rw [threshold_eq ν sy] at b
    exact (show k/8*t ≤ threshold ν z (scaledValue z) by linarith only [b,d1,up (q (readBoard z))]).trans (le_abs_self _)
  · have b := threshold_mono ν z (show scaledValue z ≤ -t by linarith)
    have d1 := down _ opt.2.1 (hq (by linarith))
    rw [threshold_eq ν sy z (-t),neg_neg] at b
    exact (show k/8*t ≤ -threshold ν z (scaledValue z) by linarith only [b,d1,up (p (readBoard z))]).trans (neg_le_abs _)

theorem triangular_tail_for (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ)
    (geom : exclusion μ) : ∃ C>0, ∃ c>0, ∃ K>0, ∃ a>0, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, 4≤t → t≤sqrt (n+1:ℕ) →
      (law (smooth μ (A.amplitude (n+1))) (n+1) (n+1)).real {z | t < |scaledValue z|} ≤
        C*exp (-c*(n+1)) + K*exp (-a*t^2) := by
  obtain ⟨k,hk,η,hη,win⟩ := winning_score_for A μ sym h₂ hV
  obtain ⟨b,hb,c,hc,C,hC,exclude⟩ := triangular_exclusion_for A μ geom η hη
  refine ⟨2*C,by positivity,c,hc,4*exp (1/4),by positivity,k^2/256,by positivity,?_⟩
  filter_upwards [win,exclude] with n score rare t ht ts
  let N := n+1
  let ν := smooth μ (A.amplitude N)
  haveI : NoAtoms ν := noAtoms μ (A.pos (Nat.succ_pos n)).ne'
  let P := law ν N N
  let S := bad n η b
  let U := {z : Flat N N | k*t/2 < |diffScore ν z|}
  have sy := symmetric μ sym (A.amplitude N)
  have cover : {z : Flat N N | t < |scaledValue z|} ⊆ (S∪reflected ⁻¹' S)∪U := by
    intro z hz
    by_cases ex : z∈S∪reflected ⁻¹' S
    · exact Or.inl ex
    apply Or.inr
    have opt := optimal (readBoard z)
    have col : z∉S := fun h => ex (Or.inl h)
    have row : reflected z∉S := fun h => ex (Or.inr h)
    have kt := score z t ht ts hz (fun pos => by
      have g := reflected_row opt.1
      apply recover hη row g
      have h : 0<Selector.v (readBoard z) := pos_of_mul_pos_right pos (Nat.cast_nonneg _)
      exact (neg_nonpos.mpr h.le).trans (mul_nonneg hb.le (sqrt_nonneg _))) (fun neg => by
      apply recover hη col opt.2
      have h : Selector.v (readBoard z)<0 := neg_of_mul_neg_right neg (Nat.cast_nonneg _)
      exact h.le.trans (mul_nonneg hb.le (sqrt_nonneg _)))
    change k*t/2 < |diffScore ν z|
    exact lt_of_lt_of_le (half_lt_self (mul_pos hk (by linarith))) kt
  have refl : P.real (reflected ⁻¹' S) ≤ P.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((reflected_pres ν N sy).measure_preimage_le S)
  have tg : 0<t := by linarith
  have g := ScoreTails.diffuse_diff_tail ν sy N (Nat.succ_pos _) (k*t/2) (half_pos (mul_pos hk tg))
  have tot := (measureReal_mono (μ := P) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add le_rfl refl)) g))
  have gauss : 4*exp (1/4-(k*t/2)^2/64)=(4*exp (1/4))*exp (-(k^2/256)*t^2) := by
    rw [mul_assoc,←exp_add]; congr 2; ring
  rw [gauss] at tot
  change P.real S ≤ _ at rare
  linarith only [tot,rare]

theorem triangular_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ)
    (geom : exclusion μ) : ∃ C>0, ∃ c>0, ∃ K>0, ∃ a>0, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, 4≤t → t≤sqrt (n+1:ℕ) →
      (law (smooth μ (radius (n+1))) (n+1) (n+1)).real {z | t < |scaledValue z|} ≤
        C*exp (-c*(n+1)) + K*exp (-a*t^2) :=
  triangular_tail_for inverseSquare μ sym h₂ hV geom

theorem raw_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ)
    (geom : exclusion μ) : ∃ C>0, ∃ c>0, ∃ K>0, ∃ a>0, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, 8≤t → t≤sqrt (n+1:ℕ) →
      (law μ (n+1) (n+1)).real {z | t < |scaledValue z|} ≤
        C*exp (-c*(n+1)) + K*exp (-a*t^2) := by
  obtain ⟨C,hC,c,hc,K,hK,a,ha,H⟩ := triangular_tail μ sym h₂ hV geom
  refine ⟨C,hC,c,hc,K,hK,a/4,by positivity,?_⟩
  filter_upwards [H,radius_small.eventually_le_const zero_lt_one] with n tail small t ht ts
  let N := n+1
  let ν := smooth μ (radius N)
  let I := Fin N × Fin N
  let P := source μ I
  haveI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  have meas (x : ℝ) : MeasurableSet {z : Flat N N | x < |scaledValue z|} :=
    measurableSet_lt measurable_const ((measurable_const.mul (measurable_v.comp (by unfold readBoard; fun_prop))).abs)
  have inc : original ⁻¹' {z : Flat N N | t < |scaledValue z|} ⊆
      perturbed (radius N) ⁻¹' {z : Flat N N | t/2 < |scaledValue z|} := by
    intro z hz
    have h := (abs_abs_sub_abs_le_abs_sub (scaledValue (original z)) (scaledValue (perturbed (radius N) z))).trans
      ((abs_sub_comm _ _).trans_le (value_error (Nat.succ_pos n) (radius_pos (Nat.succ_pos n)).le z))
    have u := (abs_le.mp (h.trans small)).2
    change t < |scaledValue (original z)| at hz
    change t/2 < |scaledValue (perturbed (radius N) z)|
    linarith
  have bridge := measureReal_mono (μ := P) inc
  dsimp only [P,Measure.real] at bridge
  rw [(original_pres μ I).measure_preimage (meas t).nullMeasurableSet,
    (perturbed_pres μ I (radius N)).measure_preimage (meas (t/2)).nullMeasurableSet] at bridge
  have h := bridge.trans (tail (t/2) (by linarith) (by linarith))
  convert h using 3
  ring

theorem triangular_shape_for (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ)
    (geom : exclusion μ) (η : ℝ) (hη : 0<η) :
    Tendsto (fun n : ℕ => (law (smooth μ (A.amplitude (n+1))) (n+1) (n+1)).real (shapeFailure η n))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,c,hc,K,hK,a,ha,tail⟩ := triangular_tail_for A μ sym h₂ hV geom
  obtain ⟨b,hb,f,hf,D,hD,exc⟩ := triangular_exclusion_for A μ geom η hη
  let g := min b 1
  have hg : 0<g := lt_min hb zero_lt_one
  let N (n : ℕ) := n+1
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have grow' : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp grow
  have decay (u : ℝ) (hu : 0<u) (W : ℝ) : Tendsto (fun n : ℕ => W*exp (-u*(N n))) atTop (𝓝 0) := by
    simpa only [N,Function.comp_def,neg_mul,mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hu)).const_mul W
  have lim := ((decay f hf D).add (decay f hf D)).add ((decay c hc C).add (decay (a*g^2) (by positivity) K))
  simp only [add_zero] at lim
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ lim
  filter_upwards [tail,exc,(grow'.const_mul_atTop hg).eventually_ge_atTop 4] with n tbd badBound ht
  let ν := smooth μ (A.amplitude (N n))
  let P := law ν (N n) (N n)
  let S := bad n η b
  let t := g*sqrt (N n)
  let V := {z : Flat (N n) (N n) | t < |scaledValue z|}
  have s0 : 0<sqrt (N n) := sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos n)
  have sn : (sqrt (N n))^2=(N n:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have ts : t≤sqrt (N n) := by simpa [t] using mul_le_mul_of_nonneg_right (min_le_right b 1) s0.le
  have cap (r : ℝ) (w : Fin (N n) → ℝ) (hw : IsStrategy w) (bound : (N n:ℝ)*r≤t) :
      r≤b*length₂ w := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<N n by dsimp [N]; positivity)
    have h1 := mul_le_mul_of_nonneg_left (norm_floor w hw) (mul_nonneg hb.le s0.le)
    have h2 : t≤b*sqrt (N n) := mul_le_mul_of_nonneg_right (min_le_left b 1) s0.le
    calc
      (N n:ℝ)*r ≤ t := bound
      _ ≤ b*sqrt (N n) := h2
      _ ≤ (b*sqrt (N n))*(sqrt (N n)*length₂ w) := by simpa only [mul_one] using h1
      _ = _ := by linear_combination b*length₂ w*sn
  have cover : shapeFailure η n ⊆ (S ∪ reflected ⁻¹' S) ∪ V := by
    intro z hz
    by_contra no
    have qgood : z∉S := fun h => no (Or.inl (Or.inl h))
    have pgood : reflected z∉S := fun h => no (Or.inl (Or.inr h))
    have vbd : |scaledValue z|≤t := le_of_not_gt (fun h => no (Or.inr h))
    have opt := optimal (readBoard z)
    apply hz
    exact ⟨recover hη qgood opt.2 (cap _ _ opt.2.1 ((le_abs_self _).trans vbd)),
      recover hη pgood (reflected_row opt.1) (cap _ _ opt.1.1 (by
        simpa only [scaledValue,mul_neg] using (neg_le_abs _).trans vbd))⟩
  have refL : P.real (reflected ⁻¹' S) ≤ P.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((reflected_pres ν (N n) (symmetric μ sym _)).measure_preimage_le S)
  have vtail := tbd t ht ts
  have e : -a*t^2= -(a*g^2)*(N n) := by dsimp only [t]; rw [mul_pow,sn]; ring
  rw [e] at vtail
  have bad' : P.real S ≤ D*exp (-f*(N n)) := by simpa [N] using badBound
  have vtail' : P.real V ≤ C*exp (-c*(N n))+K*exp (-(a*g^2)*(N n)) := by simpa [N] using vtail
  exact (measureReal_mono (μ := P) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add bad' (refL.trans bad'))) vtail'))

theorem triangular_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ)
    (geom : exclusion μ) (η : ℝ) (hη : 0<η) :
    Tendsto (fun n : ℕ => (law (smooth μ (radius (n+1))) (n+1) (n+1)).real (shapeFailure η n))
      atTop (𝓝 0) :=
  triangular_shape_for inverseSquare μ sym h₂ hV geom η hη

end GameUniqueness.SmoothedValueShape
