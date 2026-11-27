import MatrixGames.SmoothedValueTailsAndShape
import MatrixGames.StandardizedValueMoments

/-! The moderate-deviation bound for an arbitrary symmetric cell law controls
every positive moment on typical boards. The tail beyond the cutoff is
handled by the finite-variance rare-board estimate in GoodTails. -/
namespace GameUniqueness.GeneralValueTails
open Set Filter MeasureTheory ProbabilityTheory Real ActualSupport ActualDeletion ScoreInversion
open scoped Topology

theorem bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ, x^2 ∂μ) (geom : FeasibleShape.exclusion μ) : Nonempty (TypicalValueBounds μ) := by
  obtain ⟨C,hC,c,hc,K,hK,a,ha,raw⟩ := SmoothedValueShape.raw_tail μ sym h₂ hv geom
  let N := fun n : ℕ => n+1
  let f := fun n (b : Fin (N n) → Fin (N n) → ℝ) => ((N n):ℝ)*boardValue (Nat.succ_pos n) b
  let E := fun n => {b | sqrt (N n) < |f n b|}
  have mf (n : ℕ) : Measurable (f n) := measurable_const.mul (measurable_boardValue _)
  have tail : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 8≤t → t≤sqrt (N n) →
      (iidColumns μ (N n)).real {b | t < |f n b|} ≤ C*exp (-c*(N n))+K*exp (-a*t^2) := by
    filter_upwards [raw] with n h t ht hs
    let m := N n
    let e := fun (b : Fin m → Fin m → ℝ) (i : Fin m × Fin m) => b i.2 i.1
    have mp : MeasurePreserving e (iidColumns μ m) (law μ m m) :=
      (iidColumns_flatten μ m).comp (iidColumns_transpose μ m)
    have v (b) : scaledValue (e b) = f n b := by
      obtain ⟨p,q,hp,hq⟩ := boardValue_spec (Nat.succ_pos n) b
      unfold scaledValue f
      congr 1
      exact saddle_value_unique (Selector.optimal (readBoard (e b))).1 (Selector.optimal _).2 hp hq
    have hm : Measurable (scaledValue (N:=m)) := by
      have rr : Measurable (@readBoard (Fin m) (Fin m)) := by unfold readBoard; fun_prop
      exact measurable_const.mul (Selector.measurable_v.comp rr)
    have eqn : {b | t < |f n b|} = e ⁻¹' {z | t < |scaledValue z|} := by
      ext b; change t < |f n b| ↔ t < |scaledValue (e b)|; rw [v]
    rw [eqn,Measure.real,mp.measure_preimage (measurableSet_lt measurable_const hm.abs).nullMeasurableSet]
    simpa only [N,Nat.cast_add,Nat.cast_one] using h t ht hs
  let d := min c a
  have hd : 0<d := lt_min hc ha
  have dc : d≤c := min_le_left _ _
  have da : d≤a := min_le_right _ _
  let B := C+K+exp (64*d)
  have big : C+K ≤ B := le_add_of_nonneg_right (exp_pos _).le
  have rare (n : ℕ) : -c*(N n)≤ -d*(N n) := mul_le_mul_of_nonneg_right (neg_le_neg dc) (Nat.cast_nonneg _)
  refine ⟨⟨E, fun n => measurableSet_lt measurable_const (mf n).abs,
    C+K,d,B,d,hd,by dsimp [B]; positivity,hd,?_,?_⟩⟩
  · filter_upwards [tail,eventually_ge_atTop 64] with n hn hn'
    have nn : (64:ℝ)≤N n := by exact_mod_cast (show 64≤N n by dsimp [N]; omega)
    have hs : 8≤sqrt (N n) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith only [nn])
    have t := hn _ hs le_rfl
    rw [sq_sqrt (Nat.cast_nonneg _)] at t
    have a' : -a*(N n) ≤ -d*(N n) := mul_le_mul_of_nonneg_right (neg_le_neg da) (Nat.cast_nonneg _)
    have z := add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (rare n)) hC.le)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr a') hK.le)
    apply (t.trans z).trans_eq
    rw [←add_mul]
    simp [N]
  · filter_upwards [tail] with n hn t ht
    let P := iidColumns μ (N n)
    haveI : IsProbabilityMeasure P := by
      unfold P iidColumns
      letI : ∀ _i : Fin (N n), IsProbabilityMeasure (Measure.pi fun _ : Fin (N n) => μ) :=
        fun _ => Measure.pi.instIsProbabilityMeasure _
      exact Measure.pi.instIsProbabilityMeasure _
    let S := (E n)ᶜ ∩ {b | t < |f n b|}
    change P.real S ≤ B*exp (-d*t^2)
    by_cases small : t≤8
    · apply (measureReal_le_one (μ:=P)).trans
      have t2 := sq_le_sq' (by linarith : -(8:ℝ)≤t) small
      have b : exp (64*d) ≤ B := le_add_of_nonneg_left (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_right b (exp_pos _).le)
      rw [←exp_add,one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left t2 hd.le]
    by_cases cap : t≤sqrt (N n)
    · have ts : t^2 ≤ N n := by
        have q := sq_le_sq' ((neg_nonpos.mpr (sqrt_nonneg _)).trans ht.le) cap
        simpa only [sq_sqrt (Nat.cast_nonneg _)] using q
      have cf := (rare n).trans (mul_le_mul_of_nonpos_left ts (neg_nonpos.mpr hd.le))
      have aa := mul_le_mul_of_nonneg_right (neg_le_neg da) (sq_nonneg t)
      have top := (measureReal_mono (μ:=P) (show S ⊆ {b | t < |f n b|} from inter_subset_right)).trans
        (hn t (le_of_not_ge small) cap)
      exact (top.trans (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr cf) hC.le)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr aa) hK.le))).trans
        ((add_mul C K _).symm.le.trans (mul_le_mul_of_nonneg_right big (exp_pos _).le))
    · have eqn : S=∅ := eq_empty_iff_forall_not_mem.mpr fun z hz => hz.1 ((lt_of_not_ge cap).trans hz.2)
      rw [eqn,measureReal_empty]
      dsimp [B]; positivity

/-- No hypothesis on the atomic mass occurs in the upgrade from weak
convergence of actual values to all moments and the original standard deviation. -/
theorem moments_sd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2) (geom : FeasibleShape.exclusion μ)
    (weak : Tendsto (valueLaw μ 0 σ) atTop (𝓝 targetValueLaw)) :
    (∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
      ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ|^s ∂iidColumns μ (n+1)) atTop
      (𝓝 ((π/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)))) ∧
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*sqrt (variance (boardValue (Nat.succ_pos n)) (iidColumns μ (n+1)))/σ)
      atTop (𝓝 (π/2)) := by
  obtain ⟨T⟩ := bounds μ sym h₂ (var ▸ sq_pos_of_pos hσ) geom
  have H := StandardValueMoments.moments_of_weak_bounds μ σ hσ h₂ var weak T
  refine ⟨H,FluctuationMoments.value_sd_of_second μ sym σ hσ ?_⟩
  have g : (∫ x : ℝ, x^2 ∂(stdGaussian : Measure ℝ))=1 := GaussianBridge.gaussian_second.2
  simpa only [Real.rpow_two,sq_abs,g,mul_one] using H 2 (by norm_num)

/-- With exponentially high probability, all exact optimizers on the
original square simultaneously have the stated shape. This includes
every choice on a positive-dimensional optimal face. -/
theorem all_optimizers_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ, x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (η : ℝ) (hη : 0<η) :
    ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ¬ ((∀ p, RowOptimalAt (readBoard z) (Selector.v (readBoard z)) p → ValueFromShape.Close p η) ∧
         (∀ q, ColOptimalAt (readBoard z) (Selector.v (readBoard z)) q → ValueFromShape.Close q η))}
      ≤ C*exp (-c*(n+1)) := by
  obtain ⟨b,hb,c,hc,C,hC,H⟩ := geom η hη
  obtain ⟨K,hK,e,he,L,hL,a,ha,tail⟩ := SmoothedValueShape.raw_tail μ sym h₂ hv geom
  let g := min b 1
  have hg : 0<g := lt_min hb zero_lt_one
  let d := min (min c e) (a*g^2)
  have hd : 0<d := lt_min (lt_min hc he) (mul_pos ha (sq_pos_of_pos hg))
  refine ⟨2*C+K+L,by positivity,d,hd,?_⟩
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have roots : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp grow
  filter_upwards [H,tail,(roots.const_mul_atTop hg).eventually_ge_atTop 8] with n bad val large
  let N := n+1
  let P := law μ N N
  let S := FeasibleShape.bad n η b
  let t := g*sqrt N
  let T := {z : Flat N N | t < |scaledValue z|}
  have sq := sq_sqrt (Nat.cast_nonneg N : (0:ℝ)≤N)
  have cap : t≤sqrt N := by
    simpa [t] using mul_le_mul_of_nonneg_right (min_le_right b 1) (sqrt_nonneg (N:ℝ))
  have cutoff (w : Fin N → ℝ) (h : IsStrategy w) {v : ℝ} (small : (N:ℝ)*v≤t) :
      v ≤ b*Residual.length₂ w := by
    have hs : 0<sqrt N := sqrt_pos.mpr (by positivity)
    have bound := mul_le_mul_of_nonneg_left (FeasibleShape.norm_floor w h) (mul_nonneg hb.le hs.le)
    apply le_of_mul_le_mul_left _ (by positivity : 0<(N:ℝ))
    have base : t≤b*sqrt N := mul_le_mul_of_nonneg_right (min_le_left b 1) hs.le
    calc _ ≤ t := small
         _ ≤ b*sqrt N := base
         _ ≤ (b*sqrt N)*(sqrt N*Residual.length₂ w) := by simpa only [mul_one] using bound
         _ = _ := by linear_combination b*Residual.length₂ w*sq
  have cover : {z : Flat N N | ¬ ((∀ p, RowOptimalAt (readBoard z) (Selector.v (readBoard z)) p → ValueFromShape.Close p η) ∧
        (∀ q, ColOptimalAt (readBoard z) (Selector.v (readBoard z)) q → ValueFromShape.Close q η))} ⊆
      (S∪FeasibleShape.reflected ⁻¹' S) ∪ T := by
    intro z hz
    by_contra no
    have col : z∉S := fun u => no (Or.inl (Or.inl u))
    have row : FeasibleShape.reflected z∉S := fun u => no (Or.inl (Or.inr u))
    have v := le_of_not_gt (fun (h : t < |scaledValue z|) => no (Or.inr h))
    apply hz
    constructor
    · intro p hp
      have h := FeasibleShape.reflected_row hp
      apply FeasibleShape.recover hη row h (cutoff p h.1 ?_)
      simpa only [scaledValue,mul_neg] using (neg_le_abs (scaledValue z)).trans v
    · intro q hq
      exact FeasibleShape.recover hη col hq (cutoff q hq.1 ((le_abs_self _).trans v))
  have refP : P.real (FeasibleShape.reflected ⁻¹' S) ≤ P.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((FeasibleShape.reflected_pres μ N sym).measure_preimage_le S)
  have re (r : ℝ) (h : d≤r) : exp (-r*(N:ℝ)) ≤ exp (-d*(N:ℝ)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  have rb := mul_le_mul_of_nonneg_left (re _ ((min_le_left ..).trans (min_le_left c e))) hC.le
  have bad' : P.real S ≤ C*exp (-d*(N:ℝ)) :=
    (show P.real S ≤ C*exp (-c*(N:ℝ)) by simpa [N,S,P] using bad).trans rb
  have vl := val t large cap
  have eqn : -a*t^2= -(a*g^2)*(N:ℝ) := by dsimp only [t]; rw [mul_pow,sq]; ring
  rw [eqn] at vl
  have co : P.real T ≤ (K+L)*exp (-d*(N:ℝ)) := by
    have u := mul_le_mul_of_nonneg_left (re _ ((min_le_left ..).trans (min_le_right c e))) hK.le
    have v := mul_le_mul_of_nonneg_left (re _ (min_le_right (min c e) _)) hL.le
    apply (show P.real T≤K*exp (-e*(N:ℝ))+L*exp (-(a*g^2)*(N:ℝ)) by simpa [P,T,N] using vl).trans
    rw [add_mul]; exact add_le_add u v
  have h := (measureReal_mono (μ:=P) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add bad' (refP.trans bad'))) co))
  apply h.trans_eq
  simp only [N,Nat.cast_add,Nat.cast_one]
  ring

end GameUniqueness.GeneralValueTails
