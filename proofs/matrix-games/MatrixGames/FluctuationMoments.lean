import MatrixGames.SupportConcentration
import MatrixGames.ValueMomentsFromTypicalTails
import MatrixGames.GaussianAuxiliaryDirections
import MatrixGames.AtomlessnessOfGameValue

/-! Uniform integrability of the normalized actual support and the conversion
from moments of the actual game value to its standard deviation. -/
namespace GameUniqueness.FluctuationMoments
open Filter MeasureTheory ProbabilityTheory ActualDeletion ActualSupport Selector Set Real
open scoped Topology

noncomputable def stdSupport {N : ℕ} (z : Flat N N) : ℝ :=
  ((K (readBoard z):ℝ)-N/2)/sqrt ((N:ℝ)/8)

theorem measurable_stdSupport (N : ℕ) : Measurable (@stdSupport N) := by
  have hr : Measurable (readBoard (R := Fin N) (C := Fin N)) := by unfold readBoard; fun_prop
  have h := (Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp (measurable_K.comp hr)
  exact (h.sub_const _).div_const _

noncomputable def supportLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(law μ N N).map (@stdSupport N), isProbabilityMeasure_map (measurable_stdSupport N).aemeasurable⟩

lemma support_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (N : ℕ) (hn : 0<N) (t : ℝ) (ht : 0<t) :
    (law μ N N).real {z | t < |stdSupport z|} ≤ (4*exp (1/4))*exp (-(1/128)*t^2) := by
  let s := sqrt ((N:ℝ)/8)
  let h := t*s/N
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hs : 0<s := sqrt_pos.mpr (by positivity)
  have hs2 : s^2=(N:ℝ)/8 := Real.sq_sqrt (by positivity)
  have hh : 0<h := div_pos (mul_pos ht hs) hn'
  have ratio (z : Flat N N) : |stdSupport z| *s/N = |(K (readBoard z):ℝ)/N-1/2| := by
    unfold stdSupport
    rw [abs_div,abs_of_pos hs,div_mul_cancel₀ _ hs.ne', ←abs_of_pos hn',←abs_div]
    apply congrArg abs
    rw [abs_of_pos hn']
    field_simp; ring_nf; simp
  have sub : {z : Flat N N | t < |stdSupport z|} ⊆
      {z | h ≤ |(K (readBoard z):ℝ)/N-1/2|} := by
    intro z hz
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hz) hs.le) hn'.le).trans_eq (ratio z)
  by_cases h1 : h ≤ 1
  · have H := (measureReal_mono sub).trans (SupportConcentration.iid_support_concentration μ sym N hn h hh h1)
    have eqn : (N:ℝ)*h^2/16 = (1/128)*t^2 := by dsimp only [h]; rw [div_pow,mul_pow,hs2]; field_simp; ring
    rw [eqn,Real.exp_sub] at H
    exact H.trans_eq (by rw [neg_mul,Real.exp_neg]; ring)
  · have emp : {z : Flat N N | t < |stdSupport z|}=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro z hz
      have hk : (K (readBoard z):ℝ)≤N := by exact_mod_cast (show K (readBoard z)≤N by simpa [K] using Finset.card_le_univ (support (p (readBoard z))))
      have u := (div_le_one hn').mpr hk
      have l : 0≤(K (readBoard z):ℝ)/N := by positivity
      exact h1 ((sub hz).trans (abs_le.mpr ⟨by linarith,by linarith⟩))
    rw [emp,measureReal_empty]; positivity

theorem fourth_of_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ)
    {A c : ℝ} (hA : 0≤A) (hc : 0<c) (tail : ∀ t>0,
    (law μ N N).real {z | t < |stdSupport z|} ≤ A*exp (-c*t^2)) :
    Integrable (fun x : ℝ => x^4) (supportLaw μ N : Measure ℝ) ∧
    (∫ x : ℝ, x^4 ∂(supportLaw μ N : Measure ℝ)) ≤ gaussianMomentBound 4 A c := by
  have mp : MeasurePreserving (@stdSupport N) (law μ N N) (supportLaw μ N : Measure ℝ) :=
    ⟨measurable_stdSupport N,rfl⟩
  have meas : Measurable (fun x : ℝ => x^4) := by fun_prop
  have finite : Set.Finite (range (@stdSupport N)) := by
    apply Set.Finite.subset ((Finset.range (N+1)).finite_toSet.image (fun k : ℕ => ((k:ℝ)-N/2)/sqrt ((N:ℝ)/8)))
    rintro _ ⟨z,rfl⟩
    exact ⟨K (readBoard z),Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [K] using Finset.card_le_univ (support (p (readBoard z))))),rfl⟩
  obtain ⟨B,hB⟩ := (finite.image (fun x : ℝ => ‖x^4‖)).bddAbove
  have fi : Integrable (fun z : Flat N N => (stdSupport z)^4) (law μ N N) :=
    (memLp_one_iff_integrable.mp (MemLp.of_bound (((measurable_stdSupport _).pow_const 4).aestronglyMeasurable) B
      (.of_forall fun z => hB ⟨_,⟨z,rfl⟩,rfl⟩)))
  have e (x : ℝ) : |x|^(4:ℝ) = x^4 := by
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  refine ⟨(mp.integrable_comp meas.aestronglyMeasurable).mp fi,?_⟩
  rw [←mp.map_eq,integral_map mp.measurable.aemeasurable meas.aestronglyMeasurable]
  have T := gaussian_tail_integral_bound (law μ N N) (fun z => |stdSupport z|)
    (measurable_stdSupport N).abs (fun _ => abs_nonneg _) (r := 4) (by norm_num)
    hA hc (by simpa only [e] using fi) tail
  simpa only [e,Function.comp_def] using T

theorem support_fourth (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (N : ℕ) (hn : 0<N) :
    Integrable (fun x : ℝ => x^4) (supportLaw μ N : Measure ℝ) ∧
    (∫ x : ℝ, x^4 ∂(supportLaw μ N : Measure ℝ)) ≤ gaussianMomentBound 4 (4*exp (1/4)) (1/128) :=
  fourth_of_tail μ N (by positivity) (by norm_num) (support_tail μ sym N hn)

private theorem gauss_fourth : Integrable (fun x : ℝ => x^4) (stdGaussian : Measure ℝ) := by
  have e (x : ℝ) : x^4 = |x|^(4:ℝ) := by
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  simpa only [e] using (gaussian_moment_integrable (s := 4) (by norm_num))

/-- Weak support convergence already implies convergence of its first two
actual moments: the required fourth moment follows from the finite-size
support tail of every symmetric atomless entry law. -/
theorem gaussian_moments_of_fourth (P : ℕ → ProbabilityMeasure ℝ) (M : ℝ)
    (h4 : ∀ n : ℕ, Integrable (fun x : ℝ => x^4) (P n : Measure ℝ) ∧
      (∫ x : ℝ, x^4 ∂(P n : Measure ℝ)) ≤ M)
    (weak : Tendsto P atTop (𝓝 stdGaussian)) :
    Tendsto (fun n : ℕ => ∫ x, x ∂(P n : Measure ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x : ℝ, x^2 ∂(P n : Measure ℝ)) atTop (𝓝 1) := by
  have eq4 (x : ℝ) : (x^2)^2=x^4 := by ring
  have second := Moments.integral_tendsto_of_weak_and_square_bound P stdGaussian weak
    (fun x : ℝ => x^2) (by fun_prop) sq_nonneg M (by simpa only [eq4] using gauss_fourth)
    (.of_forall fun n => by simpa only [eq4] using h4 n)
  rw [show (∫ x : ℝ, x^2 ∂(stdGaussian : Measure ℝ))=1 from GaussianBridge.gaussian_second.2] at second
  let pos := fun x : ℝ => max x 0
  let neg := fun x : ℝ => max (-x) 0
  have part (f : ℝ → ℝ) (cf : Continuous f) (lo : ∀ x, 0≤f x) (hi : ∀ x, f x≤|x|) :
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂(stdGaussian : Measure ℝ))) ∧
      (∀ n, Integrable f (P n : Measure ℝ)) ∧ Integrable f (stdGaussian : Measure ℝ) := by
    have dom (x : ℝ) : (f x)^2 ≤ 1+x^4 := by
      have h := pow_le_pow_left₀ (lo x) (hi x) 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg (x^2-1),sq_nonneg x]
    have major (ν : Measure ℝ) [IsProbabilityMeasure ν] (f4 : Integrable (fun x : ℝ => x^4) ν) :
        Integrable (fun x => (f x)^2) ν ∧ (∫ x, (f x)^2 ∂ν) ≤ 1+ ∫ x : ℝ, x^4 ∂ν := by
      have di : Integrable (fun x : ℝ => 1+x^4) ν := (integrable_const 1).add f4
      have fi := di.mono' ((cf.pow 2).aestronglyMeasurable) (.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact dom x)
      exact ⟨fi,(integral_mono fi di dom).trans_eq (by rw [integral_add (integrable_const _) f4]; simp)⟩
    have one (ν : Measure ℝ) [IsProbabilityMeasure ν] (f4 : Integrable (fun x : ℝ => x^4) ν) : Integrable f ν :=
      ((memLp_two_iff_integrable_sq cf.aestronglyMeasurable).2 (major ν f4).1).integrable one_le_two
    exact ⟨Moments.integral_tendsto_of_weak_and_square_bound P _ weak f cf lo (1+M)
      (major _ gauss_fourth).1 (.of_forall fun n =>
        ⟨(major _ (h4 n).1).1,(major _ (h4 n).1).2.trans (add_le_add_left (h4 n).2 _)⟩),
      fun n => one _ (h4 n).1,one _ gauss_fourth⟩
  have posL := part pos (continuous_id.max continuous_const) (fun x => le_max_right ..)
    (fun x => max_le (le_abs_self _) (abs_nonneg _))
  have negL := part neg (continuous_neg.max continuous_const) (fun x => le_max_right ..)
    (fun x => max_le (neg_le_abs _) (abs_nonneg _))
  have h := posL.1.sub negL.1
  have e (x : ℝ) : pos x-neg x=x := by dsimp [pos,neg]; cases le_total 0 x with
    | inl h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    | inr h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  have zero : (∫ x : ℝ, x ∂(stdGaussian : Measure ℝ)) = 0 := by
    have g := integral_map (μ := gaussianReal 0 1) GaussianBridge.gaussian_neg.measurable.aemeasurable
      (f := id) (continuous_id.aestronglyMeasurable)
    simp only [GaussianBridge.gaussian_neg.map_eq,id_eq,integral_neg] at g
    rw [show (∫ x : ℝ, -x ∂gaussianReal 0 1) = -(∫ x : ℝ, x ∂gaussianReal 0 1) from
      integral_neg (fun x : ℝ => x)] at g
    change (∫ x : ℝ, x ∂gaussianReal 0 1) = 0
    linarith
  rw [←integral_sub posL.2.2 negL.2.2] at h
  simp only [e,zero] at h
  exact ⟨h.congr' (.of_forall fun n => by rw [←integral_sub (posL.2.1 n) (negL.2.1 n)]; simp only [e]),second⟩

theorem support_moments_of_fourth (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ)
    (h4 : ∀ n : ℕ, Integrable (fun x : ℝ => x^4) (supportLaw μ (n+1) : Measure ℝ) ∧
      (∫ x : ℝ, x^4 ∂(supportLaw μ (n+1) : Measure ℝ)) ≤ M)
    (weak : Tendsto (fun n : ℕ => supportLaw μ (n+1)) atTop (𝓝 stdGaussian)) :
    Tendsto (fun n : ℕ => ∫ x, x ∂(supportLaw μ (n+1) : Measure ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x : ℝ, x^2 ∂(supportLaw μ (n+1) : Measure ℝ)) atTop (𝓝 1) :=
  gaussian_moments_of_fourth _ M h4 weak

theorem support_moments_of_weak (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (weak : Tendsto (fun n : ℕ => supportLaw μ (n+1)) atTop (𝓝 stdGaussian)) :
    Tendsto (fun n : ℕ => ∫ x, x ∂(supportLaw μ (n+1) : Measure ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x : ℝ, x^2 ∂(supportLaw μ (n+1) : Measure ℝ)) atTop (𝓝 1) :=
  support_moments_of_fourth μ _ (fun n => support_fourth μ sym (n+1) (Nat.succ_pos n)) weak

theorem variance_of_array_moments (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (m : Tendsto (fun n : ℕ => ∫ x, x ∂(supportLaw (ν n) (n+1) : Measure ℝ)) atTop (𝓝 0))
    (sm : Tendsto (fun n : ℕ => ∫ x : ℝ, x^2 ∂(supportLaw (ν n) (n+1) : Measure ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
        (law (ν n) (n+1) (n+1)) / (n+1:ℕ)) atTop (𝓝 (1/8)) := by
  have H := (sm.sub (m.pow 2)).div_const 8
  norm_num only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero] at H
  refine H.congr' (.of_forall fun n => ?_)
  let μ := ν n
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ν n))
  let N := n+1
  let P := law μ N N
  let X := fun z : Flat N N => (K (readBoard z):ℝ)
  let s := sqrt ((N:ℝ)/8)
  have hs : s^2 = N/8 := Real.sq_sqrt (by positivity)
  have hp : 0<s := sqrt_pos.mpr (by dsimp [N]; positivity)
  have hN : (N:ℝ)≠0 := by dsimp [N]; positivity
  have hr : Measurable (readBoard (R := Fin N) (C := Fin N)) := by unfold readBoard; fun_prop
  have hx : Measurable X := (Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp (measurable_K.comp hr)
  have hlp : MemLp X 2 P := MemLp.of_bound hx.aestronglyMeasurable N (.of_forall fun z => by
    change ‖(K (readBoard z):ℝ)‖ ≤ N
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show K (readBoard z)≤N by simpa [K] using Finset.card_le_univ (support (p (readBoard z)))))
  have xi := hlp.integrable one_le_two
  have sq (z : Flat N N) : (stdSupport z)^2 = (X z ^ 2 - (N:ℝ)*X z + ((N:ℝ)/2)^2)/s^2 := by
    change ((X z-N/2)/s)^2=_
    ring
  have m2 : (∫ x : ℝ, x^2 ∂(supportLaw μ N : Measure ℝ)) =
      ((∫ z, (X z)^2 ∂P)-(N:ℝ)*(∫ z, X z ∂P)+((N:ℝ)/2)^2)/s^2 := by
    change (∫ x : ℝ, x^2 ∂(P.map stdSupport)) = _
    rw [integral_map (measurable_stdSupport N).aemeasurable (by fun_prop : AEStronglyMeasurable _ _)]
    simp_rw [sq]
    have di : Integrable (fun z => X z^2-(N:ℝ)*X z) P := hlp.integrable_sq.sub (xi.const_mul _)
    rw [integral_div,integral_add di (integrable_const (((N:ℝ)/2)^2)),
      integral_sub hlp.integrable_sq (xi.const_mul _),integral_const_mul]
    simp
  have m1 : (∫ x : ℝ, x ∂(supportLaw μ N : Measure ℝ)) =
      ((∫ z, X z ∂P)-N/2)/s := by
    change (∫ x : ℝ, x ∂(P.map stdSupport)) = _
    rw [integral_map (f := fun x : ℝ => x) (measurable_stdSupport N).aemeasurable continuous_id.aestronglyMeasurable]
    change (∫ z, (X z-N/2)/s ∂P) = _
    rw [integral_div,integral_sub xi (integrable_const _)]
    simp
  change ((∫ x : ℝ, x^2 ∂(supportLaw μ N : Measure ℝ)) -
      (∫ x : ℝ, x ∂(supportLaw μ N : Measure ℝ))^2)/8 = variance X P / N
  rw [m2,m1,variance_def' hlp]
  simp only [div_pow,hs,Pi.pow_apply]
  field_simp
  ring_nf

theorem variance_of_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : Tendsto (fun n : ℕ => ∫ x, x ∂(supportLaw μ (n+1) : Measure ℝ)) atTop (𝓝 0))
    (sm : Tendsto (fun n : ℕ => ∫ x : ℝ, x^2 ∂(supportLaw μ (n+1) : Measure ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
        (law μ (n+1) (n+1)) / (n+1:ℕ)) atTop (𝓝 (1/8)) :=
  variance_of_array_moments (fun _ => μ) m sm

theorem support_variance_of_weak (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (weak : Tendsto (fun n : ℕ => supportLaw μ (n+1)) atTop (𝓝 stdGaussian)) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
        (law μ (n+1) (n+1)) / (n+1:ℕ)) atTop (𝓝 (1/8)) :=
  (support_moments_of_weak μ sym weak).elim (variance_of_moments μ)

theorem mean_value_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (hn : 0<N) :
    (∫ b, boardValue hn b ∂iidColumns μ N)=0 := by
  have mp := AtomlessValue.reflected_iid μ sym N
  have h := integral_map (μ := iidColumns μ N) mp.measurable.aemeasurable (measurable_boardValue hn).aestronglyMeasurable
  simp only [mp.map_eq,RankGame.reflected_value,integral_neg] at h
  linarith

theorem value_sd_of_second (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (σ : ℝ) (hσ : 0<σ)
    (moment : Tendsto (fun n : ℕ => ∫ b, (((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ)^2 ∂iidColumns μ (n+1))
        atTop (𝓝 ((π/2)^2))) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*sqrt (variance (boardValue (Nat.succ_pos n)) (iidColumns μ (n+1)))/σ)
      atTop (𝓝 (π/2)) := by
  have H := moment.sqrt
  rw [Real.sqrt_sq (by positivity)] at H
  apply H.congr' (.of_forall fun n => ?_)
  dsimp only [Function.comp_def]
  rw [variance_eq_integral (measurable_boardValue _).aemeasurable,mean_value_zero μ sym]
  simp only [sub_zero]
  simp_rw [div_pow,mul_pow,div_eq_mul_inv,mul_right_comm _ _ (σ^2)⁻¹,integral_const_mul]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _), Real.sqrt_inv,
      Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_sq hσ.le]
  ring

end GameUniqueness.FluctuationMoments
