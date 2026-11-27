import MatrixGames.MaskedGaussianEmpiricalCoupling
import MatrixGames.QuantitativeShape

/-! Selecting the winning player first avoids any prior assumption on
the value or the optimizer norms when transferring a geometric exclusion
bound to the actual optimal strategies. -/
namespace GameUniqueness.FeasibleShape
open MeasureTheory ProbabilityTheory Set Filter Real Residual GaussianBridge EmpiricalCoupling
  ValueFromShape QuantitativeShape ActualSupport ActualDeletion Selector ScoreInversion
open scoped Topology ENNReal BigOperators

def bad (n : ℕ) (η b : ℝ) : Set (Flat (n+1) (n+1)) :=
  {z | ∃ u : Fin (n+1) → ℝ, (∀ i, 0≤u i) ∧ energy u=1 ∧ separated n η u ∧
    ∀ i, rowPay (readBoard z) u i ≤ b}

def exclusion (μ : Measure ℝ) := ∀ η>0, ∃ b>0, ∃ c>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,
  (law μ (n+1) (n+1)).real (bad n η b) ≤ C*exp (-c*(n+1))

theorem norm_floor {N : ℕ} (w : Fin N → ℝ) (hw : IsStrategy w) :
    1 ≤ sqrt N*length₂ w := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin N => (1:ℝ)) w
  simpa [length₂,energy,hw.2] using h

theorem recover {n : ℕ} {η b V : ℝ} {z : Flat (n+1) (n+1)}
    (hη : 0<η) (outside : z ∉ bad n η b) {w : Fin (n+1) → ℝ}
    (hw : ColOptimalAt (readBoard z) V w) (hb : V≤b*length₂ w) : Close w η := by
  let l := length₂ w
  have nt := norm_floor w hw.1
  have hl : 0<l := by
    change 1 ≤ sqrt (n+1:ℕ)*l at nt
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg (n+1:ℕ)) h]
  let u := fun j => w j/l
  have unit : energy u=1 := by
    have eq : l^2=energy w := Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    dsimp [energy,u]; simp only [div_pow,←Finset.sum_div]
    exact (div_eq_one_iff_eq (pow_ne_zero 2 hl.ne')).mpr eq.symm
  have negSep : ¬separated n η u := by
    intro h
    apply outside
    refine ⟨u,fun j => div_nonneg (hw.1.1 j) hl.le,unit,h,fun i => ?_⟩
    change (∑ j, readBoard z i j*(w j/l)) ≤ b
    simp only [←mul_div_assoc,←Finset.sum_div]
    exact (div_le_iff₀ hl).2 ((hw.2 i).trans hb)
  unfold separated at negSep
  push_neg at negSep
  obtain ⟨Q,inst,pf,pg,cheap⟩ := negSep
  letI := inst
  have s : (∑ i,u i)=1/l := by simp [u,←Finset.sum_div,hw.1.2]
  refine ⟨u,⟨Q,inst⟩,unit,by rw [s]; positivity,?_,fun j => by
    change (Q.map Prod.fst).real {j} = _
    rw [pf]; exact uniform_point n j,pg,?_⟩
  · funext i; rw [s]; dsimp [u]; field_simp
  · let f := fun t : Fin (n+1) × ℝ => |sqrt (n+1:ℕ)*u t.1-sqrt 2*max t.2 0|
    have sqi : Integrable (fun t => (f t)^2) Q := by
      simpa only [f,sq_abs] using integrable_cost Q pf pg u
    have um : Measurable u := Measurable.of_discrete
    have fm : Measurable f := ((measurable_const.mul (um.comp measurable_fst)).sub
      (measurable_const.mul (measurable_snd.max measurable_const))).abs
    have hL : MemLp f 2 Q := (memLp_two_iff_integrable_sq fm.aestronglyMeasurable).2 sqi
    have hv := variance_nonneg f Q
    rw [variance_def' hL] at hv
    have hc : (∫ t, (f t)^2 ∂Q) < η^2 := by simpa only [cost,f,sq_abs] using cheap
    change (∫ t, f t ∂Q) ≤ η
    change 0 ≤ (∫ t, (f t)^2 ∂Q)-(∫ t, f t ∂Q)^2 at hv
    exact (sq_le_sq₀ (integral_nonneg (fun _ => abs_nonneg _)) hη.le).mp
      (by linarith only [hc,hv])

def reflected {N : ℕ} (z : Flat N N) (ij : Fin N × Fin N) := - z (ij.2,ij.1)

theorem reflected_pres (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ)
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    MeasurePreserving (@reflected N) (law μ N N) (law μ N N) :=
  (BandLaw.preserve_coordinates μ (fun (_ : Fin N × Fin N) a => -a) (fun _ => sym)).comp
    (TieRates.iid_restrict μ (Equiv.prodComm (Fin N) (Fin N)).toEmbedding)

theorem reflected_row {N : ℕ} {z : Flat N N} {w : Fin N → ℝ} {V : ℝ}
    (hw : RowOptimalAt (readBoard z) V w) : ColOptimalAt (readBoard (reflected z)) (-V) w := by
  refine ⟨hw.1,fun j => ?_⟩
  simpa only [rowPay,colPay,reflected,readBoard,mul_neg,neg_mul,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hw.2 j)

theorem pass_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (w : Fin N → ℝ) :
    Monotone (centeredPass μ w) := by
  letI : IsProbabilityMeasure (WeightedChar.projectionLaw μ w) := by
    unfold WeightedChar.projectionLaw; apply isProbabilityMeasure_map; apply Measurable.aemeasurable; fun_prop
  intro x y h
  unfold centeredPass
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact sub_le_sub_right (measureReal_mono (Iic_subset_Iic.mpr (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)))) _

theorem pass_reflect (μ : Measure ℝ) [IsProbabilityMeasure μ] (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {N : ℕ} (hN : 0<N) (w : Fin N → ℝ) {t : ℝ} (ht : 0<t) :
    centeredPass μ w (-t) ≤ -centeredPass μ w (t/2) := by
  let ν := WeightedChar.projectionLaw μ w
  letI : IsProbabilityMeasure ν := by
    dsimp [ν,WeightedChar.projectionLaw]; apply isProbabilityMeasure_map; apply Measurable.aemeasurable; fun_prop
  have H := CentralCDF.cdf_symm ν (CentralCDF.projection_symmetric μ sym w) (-t/N)
  have h : t/2/(N:ℝ)< -(-t/N) := by rw [neg_div,neg_neg]; exact div_lt_div_of_pos_right (half_lt_self ht) (by exact_mod_cast hN)
  have K := measureReal_mono (μ := ν) (Iic_subset_Iio.mpr h)
  change sqrt N*(ν.real (Iic (-t/N))-1/2) ≤ -(sqrt N*(ν.real (Iic (t/2/N))-1/2))
  rw [←mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)

private theorem winning_score (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ) :
    ∃ κ>0, ∃ η>0, ∃ M : ℕ, ∀ N≥M, ∀ hn : 0<N, ∀ z : Flat N N, ∀ t : ℝ,
      2≤t → t≤sqrt N → t < |scaledValue z| →
      (0<scaledValue z → Close (p (readBoard z)) η) →
      (scaledValue z<0 → Close (q (readBoard z)) η) → κ*t ≤ |diffScore μ z| := by
  obtain ⟨k,hk,η,hη,M,gain⟩ := ModerateShape.uniform_increment μ sym h₂ hV
  refine ⟨k/4,by positivity,η,hη,M,?_⟩
  intro N hM hn z t ht hb hv hp hq
  have ht' : 0<t := by linarith
  have up (w : Fin N → ℝ) : 0≤centeredPass μ w t :=
    (ModerateShape.centered_signs μ sym hn w t ht').1.trans (pass_mono μ w ht'.le)
  have down (w : Fin N → ℝ) (h : Close w η) : centeredPass μ w (-t) ≤ -(k/4*t) := by
    have H := ModerateShape.positive_steps μ w hk (t := t/2) (by linarith)
      (ModerateShape.centered_signs μ sym hn w t ht').1
      (fun _ hx hx' => gain N hM w h _ hx (hx'.trans (by linarith)))
    linarith only [H,pass_reflect μ sym hn w ht']
  rw [diff_eq_threshold μ hn]
  rcases lt_abs.mp hv with a | a
  · have b := threshold_mono μ z a.le
    have d := down _ (hp (by linarith))
    rw [threshold_eq μ sym] at b
    exact (show k/4*t ≤ threshold μ z (scaledValue z) by linarith only [b,d,up (q (readBoard z))]).trans (le_abs_self _)
  · have b := threshold_mono μ z (show scaledValue z ≤ -t by linarith)
    have d := down _ (hq (by linarith))
    rw [threshold_eq μ sym z (-t),neg_neg] at b
    exact (show k/4*t ≤ -threshold μ z (scaledValue z) by linarith only [b,d,up (p (readBoard z))]).trans (neg_le_abs _)

/-- Excluding bad approximate feasible directions on a board and its
reflected transpose already supplies quantitative shape for both actual
players. Only the winning side is used to control the value first. -/
theorem of_exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ)
    (hd : (AtomicBridge.atomMass μ).toReal<1) (geom : exclusion μ) : exponentialShape μ := by
  classical
  intro η hη
  obtain ⟨κ,hκ,ξ,hξ,M,score⟩ := winning_score μ sym h₂ hV
  let ε := min η ξ
  have hε : 0<ε := lt_min hη hξ
  obtain ⟨b,hb,c,hc,C,hC,base⟩ := geom ε hε
  let g := min b 1
  have hg : 0<g := lt_min hb zero_lt_one
  obtain ⟨d,h_d,K,hK,tail⟩ := TypicalFromScores.gaussian_score_tail μ sym hd
  let rate := d*(κ*g)^2
  have hr : 0<rate := by dsimp [rate]; positivity
  refine ⟨2*C+K,by positivity,min c rate,lt_min hc hr,?_⟩
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have grow' : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp grow
  have large := grow'.const_mul_atTop hg
  filter_upwards [base,tail,eventually_ge_atTop M,large.eventually_ge_atTop 2] with n e htail nM ht
  let N := n+1
  let P := law μ N N
  let S := bad n ε b
  let t := g*sqrt N
  have s0 : 0<sqrt N := sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos n)
  have sn : (sqrt N)^2=(N:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have t0 : 0<t := mul_pos hg s0
  have ts : t≤sqrt N := by simpa [t] using mul_le_mul_of_nonneg_right (min_le_right b 1) s0.le
  have cap (r : ℝ) (w : Fin N → ℝ) (hw : IsStrategy w) (bound : (N:ℝ)*r≤t) :
      r≤b*length₂ w := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
    have h1 := mul_le_mul_of_nonneg_left (norm_floor w hw) (mul_nonneg hb.le s0.le)
    have h2 : t≤b*sqrt N := mul_le_mul_of_nonneg_right (min_le_left b 1) s0.le
    calc
      (N:ℝ)*r ≤ t := bound
      _ ≤ b*sqrt N := h2
      _ ≤ (b*sqrt N)*(sqrt N*length₂ w) := by simpa only [mul_one] using h1
      _ = _ := by linear_combination b*length₂ w*sn
  let T := {z : Flat N N | κ*t ≤ |diffScore μ z|}
  have cover : shapeFailure η n ⊆ (S ∪ reflected ⁻¹' S) ∪ T := by
    intro z hfail
    apply Classical.byContradiction
    intro out
    have col : z ∉ S := fun h => out (Or.inl (Or.inl h))
    have row : reflected z ∉ S := fun h => out (Or.inl (Or.inr h))
    have hh := optimal (readBoard z)
    have pp := reflected_row hh.1
    have closQ (h : scaledValue z≤t) := recover hε col hh.2 (cap _ _ hh.2.1 h)
    have closP (h : -(scaledValue z)≤t) := recover hε row pp
      (cap _ _ pp.1 (by simpa only [scaledValue,mul_neg] using h))
    by_cases sm : |scaledValue z|≤t
    · exact hfail ⟨(closQ ((le_abs_self _).trans sm)).mono (min_le_left _ _),
        (closP ((neg_le_abs _).trans sm)).mono (min_le_left _ _)⟩
    · apply out (Or.inr ?_)
      exact score N (by dsimp [N]; omega) (Nat.succ_pos n) z t ht ts (lt_of_not_ge sm)
        (fun v => (closP (by linarith)).mono (min_le_right _ _))
        (fun v => (closQ (by linarith)).mono (min_le_right _ _))
  have refL : P.real (reflected ⁻¹' S) ≤ P.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((reflected_pres μ N sym).measure_preimage_le S)
  have et := htail (κ*t) (mul_pos hκ t0)
  have et' : P.real T ≤ K*exp (-rate*(N:ℝ)) := by
    apply et.trans_eq
    congr 2
    dsimp only [rate,t]
    rw [mul_pow,mul_pow,sn]
    ring
  have bnd (s : ℝ) (le : min c rate≤s) : exp (-s*N) ≤ exp (-(min c rate)*N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) (Nat.cast_nonneg _))
  have hrare : P.real S ≤ C*exp (-(min c rate)*N) := by
    apply le_trans (by simpa [N,S,P] using e : P.real S ≤ C*exp (-c*N))
    exact mul_le_mul_of_nonneg_left (bnd c (min_le_left ..)) hC.le
  have upper := (measureReal_mono (μ := P) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hrare (refL.trans hrare)))
      (et'.trans (mul_le_mul_of_nonneg_left (bnd rate (min_le_right ..)) hK.le))))
  apply upper.trans_eq
  simp only [N,Nat.cast_add,Nat.cast_one]
  ring

end GameUniqueness.FeasibleShape
