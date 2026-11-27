import MatrixGames.FairLatticeAnticoncentration
import MatrixGames.MiddleFrequencyDamping

/-! Lattice separation bounds for the projection of any symmetric entry law.
A single draw from the magnitude window is shared across all coefficients in
the cosine deficit; no regularity of the entry distribution is required. -/
namespace GameUniqueness.SymmetricLatticeBounds
open Real MeasureTheory ProbabilityTheory Set WeightedChar FairLatticeAnticoncentration
open scoped BigOperators

private theorem deficit (u : ℝ) : 8*(u-(round u:ℝ))^2 ≤ 1-cos (2*π*u) := by
  let x := u-(round u:ℝ)
  have H : |2*π*x|≤π := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*π)]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_sub_round u) (by positivity : 0≤2*π)]
  have idn : cos (2*π*u)=cos (2*π*x) := by
    rw [show 2*π*u=2*π*x+(round u:ℝ)*(2*π) by dsimp [x]; ring,cos_add_int_mul_two_pi]
  rw [idn]
  have e : 2/π^2*(2*π*x)^2=8*x^2 := by field_simp; ring
  have h := cos_le_one_sub_mul_cos_sq H
  rw [e] at h
  change 8*x^2 ≤ 1-cos (2*π*x)
  linarith only [h]

theorem attenuation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {n : ℕ} (hn : 0<n) (w : Fin n → ℝ) {γ α D l L : ℝ}
    (hγ : 0<γ) (hl : 0<l) (sep : avoids w γ α D)
    (t : ℝ) (ht : |t| * L≤π*D) :
    ‖charFun (projectionLaw μ w) t‖ ≤
      exp (-(2*μ.real {x : ℝ | l≤|x| ∧ |x|≤L})*min ((γ*l/π)^2*t^2) (α^2)) := by
  let S := {x : ℝ | l≤|x| ∧ |x|≤L}
  let m := min ((γ*l/π)^2*t^2) (α^2)
  have nn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have meas : MeasurableSet S := (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  rw [projection_charFun]
  have bound := MiddleFrequency.product_bound μ sym w t (8*m/n) S meas
  have H : (n:ℝ)*(8*m/n)=8*m := by field_simp
  rw [H] at bound
  have gap : ∀ x ∈ S, 8*m ≤ ∑ j, (1-cos ((2*(t*w j))*x)) := by
    intro x hx
    have b : |t*x/π|≤D := by
      rw [abs_div,abs_of_pos pi_pos,abs_mul]
      exact (div_le_iff₀ pi_pos).mpr (by linarith only [(mul_le_mul_of_nonneg_left hx.2 (abs_nonneg t)).trans ht])
    have sign : |γ*l/π*t| ≤ |γ*(t*x/π)| := by
      simp only [abs_mul,abs_div,abs_of_pos hγ,abs_of_pos hl,abs_of_pos pi_pos]
      calc
        _ = γ*(|t| * l/π) := by ring
        _ ≤ _ := by gcongr; exact hx.1
    have sq := pow_le_pow_left₀ (abs_nonneg _) sign 2
    simp only [sq_abs,mul_pow] at sq
    have low : m ≤ latticeEnergy w (t*x/π) := (min_le_min_right _ (by
      simpa only [mul_pow,div_pow] using sq)).trans (sep _ b)
    apply (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ)≤8)).trans
    rw [latticeEnergy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have e : 2*π*(t*x/π*w j)=2*(t*w j)*x := by field_simp; ring
    simpa only [e] using deficit (t*x/π*w j)
  apply (bound gap).trans_eq
  congr 1
  dsimp only [m,S]
  ring

private theorem interval_of_decay (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {b T K : ℝ} (hb : 0<b) (hT : 0<T)
    (att : ∀ t ∈ Icc (-T) T, ‖charFun ν t‖ ≤ exp (-b*t^2)+K) (z : ℝ) :
    ν.real {x | |x-z|≤1/T} ≤ 4*sqrt (π/b)/T+8*K := by
  let S := Icc (-T) T
  have fi := integrable_exp_neg_mul_sq hb
  haveI : IsFiniteMeasure (volume.restrict S) := by dsimp [S]; infer_instance
  have ci : IntegrableOn (fun t : ℝ => ‖charFun ν t‖) S :=
    (integrable_const (μ:=volume.restrict S) (1:ℝ)).mono'
      stronglyMeasurable_charFun.norm.aestronglyMeasurable
      (.of_forall fun t => by simpa only [Real.norm_eq_abs,abs_norm] using norm_charFun_le_one (μ:=ν) t)
  have ints := setIntegral_mono_on ci (fi.integrableOn.add (integrable_const (μ:=volume.restrict S) _)) measurableSet_Icc att
  simp only [Pi.add_apply] at ints
  rw [integral_add fi.integrableOn (integrable_const (μ:=volume.restrict S) _),integral_const] at ints
  have mass : (volume.restrict S).real univ=2*T := by
    simp [S,measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le (by linarith : -T≤T)]; ring
  rw [mass,smul_eq_mul] at ints
  have ii := setIntegral_le_integral (s:=S) fi (.of_forall fun t => (exp_pos _).le)
  rw [integral_gaussian] at ii
  have H := FourierSmallBall.interval_le_band ν hT z
  apply H.trans
  apply (div_le_iff₀ hT).mpr
  have eqn : (4*sqrt (π/b)/T+8*K)*T=4*sqrt (π/b)+8*K*T := by rw [add_mul,div_mul_cancel₀ _ hT.ne']
  rw [eqn]
  linarith only [ints,ii]

theorem interval_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nontriv : 0 < μ {x | x ≠ (0:ℝ)})
    {γ : ℝ} (hγ : 0<γ) :
    ∃ A>0, ∃ B>0, ∃ l>0, ∀ {n : ℕ}, 0<n → ∀ (w : Fin n → ℝ) {α D T : ℝ},
      avoids w γ α D → 0<T → T≤l*D → ∀ z : ℝ,
      (projectionLaw μ w).real {x | |x-z|≤1/T} ≤ A/T+8*exp (-B*α^2) := by
  obtain ⟨l,L,hl,hL,hm⟩ := MiddleFrequency.positive_window μ nontriv
  let B := 2*μ.real {x : ℝ | l≤|x| ∧ |x|≤L}
  have hB : 0<B := by dsimp [B]; positivity
  let b := B*(γ*l/π)^2
  have hb : 0<b := by dsimp [b]; positivity
  refine ⟨4*sqrt (π/b),by positivity,B,hB,π/L,by positivity,?_⟩
  intro n hn w α D T sep hT bound z
  haveI : IsProbabilityMeasure (projectionLaw μ w) :=
    isProbabilityMeasure_map (by apply Measurable.aemeasurable; fun_prop)
  apply interval_of_decay _ hb hT _ z
  intro t ht
  have h : |t| * L≤π*D := calc
    _ ≤ (π/L*D)*L := mul_le_mul_of_nonneg_right ((abs_le.mpr ht).trans bound) hL.le
    _ = _ := by field_simp
  have atten := attenuation μ sym hn w hγ hl sep t h
  change _ ≤ exp (-B*min ((γ*l/π)^2*t^2) (α^2)) at atten
  rcases le_total ((γ*l/π)^2*t^2) (α^2) with le|le
  · rw [min_eq_left le] at atten
    exact atten.trans (by rw [show -B*((γ*l/π)^2*t^2)= -b*t^2 by dsimp [b]; ring]; linarith only [exp_pos (-B*α^2)])
  · rw [min_eq_right le] at atten
    exact atten.trans (le_add_of_nonneg_left (exp_pos _).le)

end GameUniqueness.SymmetricLatticeBounds
