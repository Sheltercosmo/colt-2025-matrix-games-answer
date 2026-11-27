import MatrixGames.MiddleFrequencyDamping
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Quadratic damping of characteristic functions from a finite window of
nonzero cell mass. All constants can be held fixed across a family of laws
having a common lower bound on this window. -/
namespace GameUniqueness.LowFrequency
open Set MeasureTheory Filter
open scoped BigOperators Topology

def window (l L : ℝ) : Set ℝ := {x | l ≤ |x| ∧ |x| ≤ L}

theorem window_measurable (l L : ℝ) : MeasurableSet (window l L) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- An explicit radius and damping coefficient for a specified window.
Neither a density nor a finite second moment is needed. -/
theorem window_quadratic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {l L : ℝ} (hl : 0 ≤ l) (hL : 0 < L)
    {u : ℝ} (hu : |u| ≤ Real.pi/(2*L)) :
    ‖charFun μ u‖ ≤ Real.exp (-(2/Real.pi^2*l^2*μ.real (window l L))*u^2) := by
  let δ := 2/Real.pi^2*(2*u)^2*l^2
  have hg (x : ℝ) (hx : x ∈ window l L) : δ ≤ 1 - Real.cos ((2*u)*x) := by
    have hx0 := hx.1
    have ht := (le_div_iff₀ (by positivity : 0 < 2*L)).mp hu
    have hud : |(2*u)*x| ≤ Real.pi := by
      calc
        _ = |u| * (2*|x|) := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
        _ ≤ |u| * (2*L) := by gcongr; exact hx.2
        _ ≤ _ := ht
    have hcos := Real.cos_le_one_sub_mul_cos_sq hud
    have hxx : l^2 ≤ x^2 := by simpa using pow_le_pow_left₀ hl hx0 2
    have hprod := mul_le_mul_of_nonneg_left hxx (show 0 ≤ (2/Real.pi^2)*(2*u)^2 by positivity)
    dsimp only [δ]
    nlinarith only [hcos,hprod]
  have h := MiddleFrequency.product_bound μ sym (fun _ : Fin 1 => (1:ℝ)) u δ (window l L)
    (window_measurable ..) (fun x hx => by simpa using hg x hx)
  simp at h
  apply h.trans_eq
  congr 1
  dsimp only [δ]
  ring

theorem cell_quadratic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (nontriv : 0 < μ {x | x ≠ (0:ℝ)}) :
    ∃ u₀ > 0, ∃ c > 0, ∀ u : ℝ, |u| ≤ u₀ → ‖charFun μ u‖ ≤ Real.exp (-c*u^2) := by
  obtain ⟨l,L,hl,hL,hD⟩ := MiddleFrequency.positive_window μ nontriv
  have hD' : 0 < μ.real (window l L) := hD
  exact ⟨_,div_pos Real.pi_pos (by positivity),_,mul_pos (mul_pos (by positivity)
    (sq_pos_of_pos hl)) hD',fun _ hu => window_quadratic μ sym hl.le hL hu⟩

/-- The Fourier arguments need to be small only on the selected coefficient
set. The remaining coefficients may be arbitrarily large or zero. -/
theorem weighted_product (μ : Measure ℝ) [IsProbabilityMeasure μ] {u₀ c a B ρ : ℝ}
    (hcell : ∀ u : ℝ, |u| ≤ u₀ → ‖charFun μ u‖ ≤ Real.exp (-c*u^2))
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hB : 0 < B) {n : ℕ} (b : Fin n → ℝ) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, a ≤ |b j| ∧ |b j| ≤ B) (hcard : ρ*n ≤ (S.card : ℝ))
    {t : ℝ} (ht : |t| ≤ u₀/B) :
    ‖∏ j, charFun μ (t*b j)‖ ≤ Real.exp (-(c*a^2*ρ)*n*t^2) := by
  classical
  let e := -(c*a^2)*t^2
  have h (j : Fin n) : ‖charFun μ (t*b j)‖ ≤ Real.exp (if j ∈ S then e else 0) := by
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      have hfreq : |t*b j| ≤ u₀ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hS j hj).2 (abs_nonneg _)).trans ((le_div_iff₀ hB).mp ht)
      apply (hcell _ hfreq).trans (Real.exp_le_exp.mpr ?_)
      have hsq : a^2 ≤ (b j)^2 := by simpa using pow_le_pow_left₀ ha (hS j hj).1 2
      have he := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c*t^2 by positivity)
      dsimp only [e]
      nlinarith only [he]
    · simpa [hj] using norm_charFun_le (μ := μ) (t := t*b j)
  rw [norm_prod]
  calc
    _ ≤ ∏ j, Real.exp (if j ∈ S then e else 0) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h j)
    _ = Real.exp ((S.card:ℝ)*e) := by rw [← Real.exp_sum]; congr 1; simp [← Finset.sum_filter, nsmul_eq_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_right hcard (show 0 ≤ c*a^2*t^2 by positivity)
      dsimp only [e]
      nlinarith only [he]

theorem positive_fraction_damping (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nontriv : 0 < μ {x | x ≠ (0:ℝ)})
    {a B ρ : ℝ} (ha : 0 < a) (hB : 0 < B) (hρ : 0 < ρ) :
    ∃ t₀ > 0, ∃ C > 0, ∀ {n : ℕ} (b : Fin n → ℝ) (S : Finset (Fin n)),
      (∀ j ∈ S, a ≤ |b j| ∧ |b j| ≤ B) → ρ*n ≤ (S.card:ℝ) →
        ∀ t : ℝ, |t| ≤ t₀ → ‖∏ j, charFun μ (t*b j)‖ ≤ Real.exp (-C*n*t^2) := by
  obtain ⟨u₀,hu,c,hc,H⟩ := cell_quadratic μ sym nontriv
  exact ⟨u₀/B,div_pos hu hB,c*a^2*ρ,by positivity,
    fun b S hs hcard t ht => weighted_product μ H hc.le ha.le hB b S hs hcard ht⟩

theorem nontriv_of_second_pos (μ : Measure ℝ) (h₂ : 0 < ∫ x : ℝ, x^2 ∂μ) :
    0 < μ {x | x ≠ (0:ℝ)} := by
  by_contra! h
  have he : ∀ᵐ x ∂μ, x = (0:ℝ) := ae_iff.mpr (nonpos_iff_eq_zero.mp h)
  have hz : (∫ x : ℝ, x^2 ∂μ) = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp [hx]
  simp only [integral_zero] at hz
  linarith

/-- A common coupling converging in probability transfers a fixed positive
window of the limiting law to every sufficiently late marginal. -/
theorem common_window_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (Y : ℕ → Ω → ℝ)
    (hX : Measurable X) (hY : ∀ n, Measurable (Y n))
    (nontriv : 0 < P {ω | X ω ≠ 0}) (conv : TendstoInMeasure P Y atTop X) :
    ∃ l > 0, ∃ L > 0, ∃ p > 0, ∀ᶠ n in atTop, p ≤ (P.map (Y n)).real (window l L) := by
  let ν := P.map X
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hX.aemeasurable
  have hν : 0 < ν {x | x ≠ (0:ℝ)} := by
    change 0 < (P.map X) {x : ℝ | x ≠ 0}
    rw [Measure.map_apply hX (show MeasurableSet {x : ℝ | x ≠ 0} from (measurableSet_singleton (0:ℝ)).compl)]
    exact nontriv
  obtain ⟨l,L,hl,hL,hD⟩ := MiddleFrequency.positive_window ν hν
  let d := l/2
  let D := X ⁻¹' window l L
  let E := fun n => (Y n) ⁻¹' window d (L+d)
  let F := fun n => {ω | d ≤ dist (Y n ω) (X ω)}
  have hd : 0 < d := by dsimp [d]; positivity
  have hPD : 0 < P.real D := by
    change 0 < (P.map X).real (window l L) at hD
    rwa [measureReal_def,Measure.map_apply hX (window_measurable ..)] at hD
  have hcont : Tendsto (fun n => P.real (F n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (conv d hd)
  refine ⟨d,hd,L+d,add_pos hL hd,P.real D/2,by positivity,?_⟩
  filter_upwards [hcont.eventually_lt_const (show 0 < P.real D/2 by positivity)] with n hn
  have incl : D ⊆ E n ∪ F n := by
    intro ω hω
    by_cases hbad : d ≤ dist (Y n ω) (X ω)
    · exact Or.inr hbad
    · left
      have he := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub (Y n ω) (X ω)).trans_lt
        (by simpa [Real.dist_eq] using lt_of_not_ge hbad))
      change l ≤ |X ω| ∧ |X ω| ≤ L at hω
      change d ≤ |Y n ω| ∧ |Y n ω| ≤ L+d
      dsimp [d] at *
      constructor <;> linarith [hω.1,hω.2,he.1,he.2]
  have hbound := (measureReal_mono (μ := P) incl).trans (measureReal_union_le (μ := P) (E n) (F n))
  rw [measureReal_def (μ := P.map (Y n)),Measure.map_apply (hY n) (window_measurable ..)]
  change P.real D / 2 ≤ P.real (E n)
  linarith

/-- The same positive Fourier radius and quadratic coefficient work for
all sufficiently late symmetric laws in an L²-convergent coupling. -/
theorem common_quadratic_of_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (Y : ℕ → Ω → ℝ)
    (hX : Measurable X) (hY : ∀ n, Measurable (Y n))
    (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (P.map (Y n)) (P.map (Y n)))
    (nontriv : 0 < P {ω | X ω ≠ 0})
    (conv : Tendsto (fun n => eLpNorm (Y n - X) 2 P) atTop (𝓝 0)) :
    ∃ u₀ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ u₀ →
      ‖charFun (P.map (Y n)) u‖ ≤ Real.exp (-c*u^2) := by
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    (fun n => (hY n).aestronglyMeasurable) hX.aestronglyMeasurable conv
  obtain ⟨l,hl,L,hL,p,hp,H⟩ := common_window_of_tendstoInMeasure P X Y hX hY nontriv hm
  refine ⟨_, div_pos Real.pi_pos (by positivity : 0 < 2*L), (2/Real.pi^2*l^2)*p, by positivity, ?_⟩
  filter_upwards [H] with n hn
  haveI := isProbabilityMeasure_map (hY n).aemeasurable (μ := P)
  intro u hu
  apply (window_quadratic (P.map (Y n)) (sym n) hl.le hL hu).trans (Real.exp_le_exp.mpr ?_)
  have hid := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2/Real.pi^2*l^2*u^2 by positivity)
  nlinarith only [hid]

open ProbabilityTheory

private noncomputable def slabMass : ℝ := (gaussianReal 0 1).real (Icc 1 2)

private theorem slabMass_pos : 0 < slabMass := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have := gaussianReal_absolutelyContinuous' 0 (show (1 : NNReal) ≠ 0 by norm_num) h
  norm_num [Real.volume_Icc] at this

/-- An explicit positive fraction of empirical coefficients must have
absolute value in [1/2,4] if an empirical coupling is close to the
positive Gaussian part in mean absolute distance. -/
theorem halfNormal_window_fraction {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ)
    (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P]
    (hi : ∀ j : Fin n, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹)
    (hz : P.map Prod.snd = gaussianReal 0 1)
    (hcost : (∫ w : Fin n × ℝ, |b w.1-Real.sqrt 2*max w.2 0| ∂P) ≤ slabMass/4) :
    ∃ S : Finset (Fin n), (∀ j ∈ S, (1:ℝ)/2 ≤ |b j| ∧ |b j| ≤ 4) ∧
      slabMass/2*n ≤ (S.card:ℝ) := by
  classical
  let S := Finset.univ.filter (fun j => (1:ℝ)/2 ≤ |b j| ∧ |b j| ≤ 4)
  let D : Set (Fin n × ℝ) := Prod.snd ⁻¹' Icc 1 2
  let E : Set (Fin n × ℝ) := ⋃ j ∈ S, Prod.fst ⁻¹' {j}
  let f := fun w : Fin n × ℝ => |b w.1-Real.sqrt 2*max w.2 0|
  let F := {w | (1:ℝ)/2 ≤ f w}
  have hb : Measurable b := measurable_of_finite b
  have mp : MeasurePreserving Prod.fst P (P.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have hy : Integrable (fun w : Fin n × ℝ => b w.1) P :=
    (mp.integrable_comp hb.aestronglyMeasurable).2 Integrable.of_finite
  have mpz : MeasurePreserving Prod.snd P (gaussianReal 0 1) := ⟨measurable_snd,hz⟩
  have hg : Integrable (fun z : ℝ => Real.sqrt 2*max z 0) (gaussianReal 0 1) := by
    apply Integrable.of_integral_ne_zero
    rw [Shape.gaussian_direction_mean]
    positivity
  have hz' := (mpz.integrable_comp hg.aestronglyMeasurable).2 hg
  have hf : Integrable f P := (hy.sub hz').abs
  have hm := mul_meas_ge_le_integral_of_nonneg (f := f) (ae_of_all _ fun _ => abs_nonneg _) hf (1/2)
  have hD : P.real D = slabMass := by
    exact congrArg ENNReal.toReal (mpz.measure_preimage measurableSet_Icc.nullMeasurableSet)
  have inc : D ⊆ E ∪ F := by
    intro w hw
    by_cases H : (1:ℝ)/2 ≤ f w
    · exact Or.inr H
    · left
      have er := abs_lt.mp (lt_of_not_ge H)
      change _ < b w.1-Real.sqrt 2*max w.2 0 ∧ b w.1-Real.sqrt 2*max w.2 0 < _ at er
      have hω : 1 ≤ w.2 ∧ w.2 ≤ 2 := hw
      rw [max_eq_left (by linarith [hω.1] : 0 ≤ w.2)] at er
      have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have hlo : (1:ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      have hup : Real.sqrt 2 ≤ (3:ℝ)/2 := by nlinarith [Real.sqrt_nonneg 2]
      have hl := mul_le_mul hlo hω.1 (by norm_num : (0:ℝ) ≤ 1) (Real.sqrt_nonneg 2)
      have hu := mul_le_mul hup hω.2 (by linarith [hω.1]) (by norm_num)
      have hlow : (1:ℝ)/2 ≤ b w.1 := by linarith [er.1]
      have hhigh : b w.1 ≤ 4 := by linarith [er.2]
      apply mem_iUnion.mpr
      refine ⟨w.1,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩
      simpa [abs_of_nonneg (show 0 ≤ b w.1 by linarith)] using And.intro hlow hhigh
  have hs : ∀ j : Fin n, P.real (Prod.fst ⁻¹' {j}) = (n:ℝ)⁻¹ := fun j =>
    (congrArg ENNReal.toReal (mp.measure_preimage (measurableSet_singleton j).nullMeasurableSet)).trans (hi j)
  have hE : P.real E ≤ (S.card : ℝ) / n := by
    simpa [E,hs,nsmul_eq_mul,div_eq_mul_inv] using (measureReal_biUnion_finset_le (μ := P) S
      (fun j => Prod.fst ⁻¹' {j}))
  have hd := (measureReal_mono (μ := P) inc).trans (measureReal_union_le (μ := P) E F)
  rw [hD] at hd
  change 1/2 * P.real F ≤ ∫ w, f w ∂P at hm
  refine ⟨S,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp
  linarith [hm.trans hcost]

/-- One uniform W₁ tolerance gives Gaussian damping on the entire
low-frequency interval for all empirical couplings and dimensions. -/
theorem halfNormal_low_band (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nontriv : 0 < μ {x | x ≠ (0:ℝ)}) :
    ∃ η > 0, ∃ t₀ > 0, ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ (b : Fin n → ℝ)
      (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P],
      (∀ j : Fin n, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹) →
      P.map Prod.snd = gaussianReal 0 1 →
      (∫ w : Fin n × ℝ, |b w.1-Real.sqrt 2*max w.2 0| ∂P) ≤ η →
      ∀ t, |t| ≤ t₀ → ‖∏ j, charFun μ (t*b j)‖ ≤ Real.exp (-C*n*t^2) := by
  have hs := slabMass_pos
  obtain ⟨t₀,ht,C,hC,h⟩ := positive_fraction_damping μ sym nontriv
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 4 by norm_num) (show 0 < slabMass/2 by positivity)
  refine ⟨slabMass/4,by positivity,t₀,ht,C,hC,?_⟩
  intro n hn b P _ hi hz hcost
  obtain ⟨S,hS,hcard⟩ := halfNormal_window_fraction hn b P hi hz hcost
  exact h b S hS hcard

end GameUniqueness.LowFrequency
