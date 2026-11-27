import MatrixGames.FluctuationConstants
import MatrixGames.AffineGameValue

namespace GameUniqueness.StandardValueMoments
open MeasureTheory ProbabilityTheory Set Filter Real ActualSupport ActualDeletion JointGameLimit
open scoped Topology

private abbrev B (N : ℕ) := Fin N → Fin N → ℝ
private def mulBoard {N : ℕ} (a : ℝ) (b : B N) (i j : Fin N) := a*b i j
private noncomputable def payoff (n : ℕ) (b : B (n+1)) := ((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b

private theorem payoff_meas (n : ℕ) : Measurable (payoff n) :=
  measurable_const.mul (measurable_boardValue _)

private theorem payoff_mul (n : ℕ) (a : ℝ) (ha : 0≤a) (b : B (n+1)) :
    payoff n (mulBoard a b) = a * payoff n b := by
  have h := boardValue_affine (Nat.succ_pos n) b a 0 ha
  simp only [add_zero] at h
  change ((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) (fun j i => a*b j i) = _
  rw [h]; unfold payoff; ring

private theorem mulBoard_pres (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ)
    (h : MeasurePreserving (fun x : ℝ => a*x) μ ν) (N : ℕ) :
    MeasurePreserving (@mulBoard N a) (iidColumns μ N) (iidColumns ν N) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => h

theorem weak_value_of_joint (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ)
    (joint : Tendsto (fun n : ℕ => pairLaw μ (n+1) σ) atTop (𝓝 target)) :
    Tendsto (valueLaw μ 0 σ) atTop (𝓝 targetValueLaw) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ joint continuous_snd
  have tr : target.map continuous_snd.measurable.aemeasurable = targetValueLaw := by
    apply Subtype.ext
    change Measure.map Prod.snd ((gaussianReal 0 1).prod _) = _
    simp
  rw [tr] at h
  refine h.congr' (.of_forall fun n => ?_)
  let N := n+1
  let e := fun (b : B N) (z : Fin N×Fin N) => b z.2 z.1
  have pres : MeasurePreserving e (iidColumns μ N) (law μ N N) :=
    (iidColumns_flatten μ N).comp (iidColumns_transpose μ N)
  have val (b : B N) : ScoreInversion.scaledValue (e b) = payoff n b := by
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec (Nat.succ_pos n) b
    unfold ScoreInversion.scaledValue payoff
    congr 1
    exact saddle_value_unique (Selector.optimal (readBoard (e b))).1 (Selector.optimal (readBoard (e b))).2 hp hq
  apply Subtype.ext
  change Measure.map Prod.snd ((law μ N N).map (pairStat N σ)) = _
  rw [Measure.map_map measurable_snd (pairStat_measurable _ _),←pres.map_eq,
    Measure.map_map (measurable_snd.comp (pairStat_measurable _ _)) pres.measurable]
  apply congrArg (fun f => Measure.map f (iidColumns μ N))
  funext b
  change ScoreInversion.scaledValue (e b)/σ = (N:ℝ)*(boardValue (Nat.succ_pos n) b-0)/σ
  rw [val,sub_zero]
  rfl

private noncomputable def rescaled_bounds (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : ℝ) (hσ : 0<σ) (sc : MeasurePreserving (fun x : ℝ => σ*x) ν μ)
    (T : TypicalValueBounds μ) : TypicalValueBounds ν where
  exceptional n := mulBoard σ ⁻¹' T.exceptional n
  measurable n := (mulBoard_pres ν μ σ sc (n+1)).measurable (T.measurable n)
  C := T.C
  c := T.c
  a := T.a*σ^2
  K := T.K
  c_pos := T.c_pos
  a_pos := mul_pos T.a_pos (sq_pos_of_pos hσ)
  K_nonneg := T.K_nonneg
  rare := by
    filter_upwards [T.rare] with n hn
    simpa only [Measure.real,(mulBoard_pres ν μ σ sc _).measure_preimage (T.measurable n).nullMeasurableSet] using hn
  tail := by
    filter_upwards [T.tail] with n htail
    intro t ht
    let S := (T.exceptional n)ᶜ ∩ {b | σ*t < |payoff n b|}
    have hm : MeasurableSet S := (T.measurable n).compl.inter (measurableSet_lt measurable_const (payoff_meas n).abs)
    have eqn : ((@mulBoard (n+1) σ ⁻¹' T.exceptional n)ᶜ ∩ {b | t < |payoff n b|}) =
        mulBoard σ ⁻¹' S := by
      ext b
      change (_ ∧ _) ↔ (_ ∧ σ*t < |payoff n (mulBoard σ b)|)
      rw [payoff_mul _ _ hσ.le,abs_mul,abs_of_pos hσ,mul_lt_mul_iff_of_pos_left hσ]
      rfl
    change (iidColumns ν (n+1)).real (_ ∩ {b | t < |payoff n b|}) ≤ _
    rw [eqn,Measure.real,(mulBoard_pres ν μ σ sc _).measure_preimage hm.nullMeasurableSet]
    apply (htail (σ*t) (mul_pos hσ ht)).trans_eq
    congr 2
    ring

/-- Weak convergence of the actual standardized value and quantitative board tails
imply every fixed positive standardized absolute moment, for any positive entry scale. -/
theorem moments_of_weak_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (hσ : 0<σ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2)
    (weak : Tendsto (valueLaw μ 0 σ) atTop (𝓝 targetValueLaw)) (bounds : TypicalValueBounds μ) :
    ∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
      ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ|^s ∂iidColumns μ (n+1)) atTop
      (𝓝 ((π/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ))) := by
  let a := σ⁻¹
  have ha : 0<a := inv_pos.mpr hσ
  let ν := μ.map (fun x : ℝ => a*x)
  have mp : MeasurePreserving (fun x : ℝ => a*x) μ ν := ⟨measurable_const_mul _,rfl⟩
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map mp.measurable.aemeasurable
  have inv : MeasurePreserving (fun x : ℝ => σ*x) ν μ := by
    refine ⟨measurable_const_mul _,?_⟩
    rw [←mp.map_eq,Measure.map_map (measurable_const_mul _) mp.measurable]
    convert Measure.map_id (μ := μ) using 1
    congr 1; funext x; dsimp [a]; field_simp
  have hi : Integrable (fun x : ℝ => x^2) ν :=
    (mp.integrable_comp (by fun_prop)).mp (by simpa [Function.comp_def,mul_pow] using h₂.const_mul (a^2))
  have unit : (∫ x : ℝ, x^2 ∂ν)=1 := by
    rw [←mp.map_eq, integral_map mp.measurable.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) ν)]
    simp only [mul_pow,integral_const_mul,var]
    dsimp [a]; field_simp
  have idn (n : ℕ) (b : B (n+1)) : payoff n (mulBoard a b)=payoff n b/σ := by
    rw [payoff_mul _ _ ha.le,div_eq_mul_inv,mul_comm]
  have laws (n : ℕ) : valueLaw ν 0 1 n = valueLaw μ 0 σ n := by
    apply Subtype.ext
    simp only [valueLaw,ProbabilityMeasure.toMeasure_map,sub_zero,div_one]
    change (iidColumns ν (n+1)).map (payoff n)=_
    rw [←(mulBoard_pres μ ν a mp _).map_eq,Measure.map_map (payoff_meas n) (mulBoard_pres μ ν a mp _).measurable]
    exact congrArg (fun f => Measure.map f (iidColumns μ (n+1))) (funext (idn n))
  let T := rescaled_bounds μ ν σ hσ inv bounds
  have moments := iid_fixed_moments_of_weak_and_good_tails ν hi unit.le
    (weak.congr' (.of_forall fun n => (laws n).symm)) T.exceptional T.measurable T.C T.c T.K T.a
    T.c_pos T.K_nonneg T.a_pos T.rare T.tail
  intro s hs
  refine (moments s hs).congr' (.of_forall fun n => ?_)
  let f := fun b => |payoff n b|^s
  have hm : Measurable f := (continuous_rpow_const hs.le).measurable.comp (payoff_meas n).abs
  change (∫ b, f b ∂iidColumns ν (n+1)) = _
  rw [←(mulBoard_pres μ ν a mp _).map_eq,integral_map (mulBoard_pres μ ν a mp _).measurable.aemeasurable hm.aestronglyMeasurable]
  change (∫ b, |payoff n (mulBoard a b)|^s ∂iidColumns μ (n+1)) = _
  simp_rw [idn]
  rfl

theorem value_moments_and_sd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : QuantitativeShape.exponentialShape μ) :
    (∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
      ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ|^s ∂iidColumns μ (n+1)) atTop
      (𝓝 ((π/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)))) ∧
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*sqrt (variance (boardValue (Nat.succ_pos n)) (iidColumns μ (n+1)))/σ)
      atTop (𝓝 (π/2)) := by
  have joint := joint_of_shape μ sym h₂ σ hσ var hd (QuantitativeShape.in_probability μ shape)
  obtain ⟨η,hη,typ⟩ := QuantitativeShape.typical_at_one_tolerance μ sym h₂ (var ▸ sq_pos_of_pos hσ) hd
  obtain ⟨T⟩ := typ (shape η hη)
  have H := moments_of_weak_bounds μ σ hσ h₂ var (weak_value_of_joint μ σ joint) T
  refine ⟨H,FluctuationMoments.value_sd_of_second μ sym σ hσ ?_⟩
  have g : (∫ x : ℝ, x^2 ∂(stdGaussian : Measure ℝ))=1 := GaussianBridge.gaussian_second.2
  simpa only [Real.rpow_two,sq_abs,g,mul_one] using H 2 (by norm_num)

end GameUniqueness.StandardValueMoments
