import MatrixGames.ProjectionIntervalAsymptotics
import Mathlib.Tactic

/-! The central distribution-function expansion, uniformly over compact
thresholds. Strict and weak comparisons are both retained for atomic laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology NNReal
namespace GameUniqueness.CentralCDF

theorem projection_symmetric {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (v : I → ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (WeightedChar.projectionLaw μ v) (WeightedChar.projectionLaw μ v) := by
  let F := fun x : I → ℝ => ∑ j, v j*x j
  have hm : Measurable F := by dsimp [F]; fun_prop
  have hp := measurePreserving_pi (f := fun (_ : I) (x : ℝ) => -x)
    (fun _ : I => μ) (fun _ : I => μ) (fun _ => sym)
  refine ⟨measurable_neg,?_⟩
  change Measure.map _ (Measure.map F _) = Measure.map F _
  rw [Measure.map_map measurable_neg hm]
  have h : (fun x : ℝ => -x) ∘ F = F ∘ (fun x : I → ℝ => fun j => -x j) := by
    funext x
    simp [F,Function.comp_def]
  rw [h, ←Measure.map_map hm hp.measurable,hp.map_eq]

private theorem cdf_open_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (u s : ℝ) (hus : u ≤ s) :
    μ.real (Iio u) + μ.real (Icc u s) = μ.real (Iic s) := by
  rw [←Iio_union_Icc_eq_Iic hus,measureReal_union _ measurableSet_Icc]
  exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hy.1) hx)

private theorem cdf_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    μ.real (Iio s) + μ.real {s} = μ.real (Iic s) := by simpa using cdf_open_add μ s s le_rfl

theorem cdf_symm (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (s : ℝ) :
    μ.real (Iic s)+μ.real (Iio (-s))=1 := by
  have h : μ.real (Iio (-s)) = μ.real (Ioi s) := by
    conv_lhs => rw [←sym.map_eq, map_measureReal_apply measurable_neg measurableSet_Iio]
    apply congrArg μ.real
    ext x
    change -(x:ℝ) < -s ↔ s < x
    exact neg_lt_neg_iff
  rw [h, ←compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic,measureReal_univ_eq_one]

private theorem bounded_monotone_uniform (f : ℕ → ℝ → ℝ) (hm : ∀ n, Monotone (f n))
    (q : ℝ) (hq : 0 ≤ q)
    (pt : ∀ x ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |f n x-q*x| ≤ ε)
    (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ M → |f n x-q*x| ≤ ε := by
  classical
  let d := ε/(4*(q+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hqd : 2*q*d ≤ ε/2 := by
    have h : (4*(q+1))*d=ε := by dsimp [d]; field_simp [(by positivity : q+1≠0)]
    linarith
  let U := fun x : ℝ => Ioo (x-d) (x+d)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -M) (b := M)).elim_finite_subcover U
    (fun _ => isOpen_Ioo) (fun x _ => mem_iUnion.mpr ⟨x, by exact ⟨by linarith,by linarith⟩⟩)
  have hEv : ∀ᶠ n in atTop, ∀ z ∈ K,
      |f n (z-d)-q*(z-d)| ≤ ε/2 ∧ |f n (z+d)-q*(z+d)| ≤ ε/2 :=
    (eventually_all_finset K).2 (fun z _ => (pt (z-d) (ε/2) (by positivity)).and
      (pt (z+d) (ε/2) (by positivity)))
  filter_upwards [hEv] with n hn x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hK (abs_le.mp hx))
  obtain ⟨hz,hx'⟩ := mem_iUnion.mp hz
  change z-d < x ∧ x < z+d at hx'
  obtain ⟨hl,hu⟩ := hn z hz
  have h1 := hm n hx'.1.le
  have h2 := hm n hx'.2.le
  have h3 := mul_le_mul_of_nonneg_left hx'.1.le hq
  have h4 := mul_le_mul_of_nonneg_left hx'.2.le hq
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1,h1,h4,hqd],
    by linarith only [(abs_le.mp hu).2,h2,h3,hqd]⟩

theorem central_cdf_of_intervals (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (μ n) (μ n))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (q : ℝ) (hq : 0 ≤ q)
    (hlocal : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |r n*(μ n).real (Icc 0 s)-s*q| ≤ ε)
    (hatom : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ, r n*(μ n).real {z} ≤ ε)
    (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ M →
      |r n*((μ n).real (Iic s)-1/2)-s*q| ≤ ε ∧
      |r n*((μ n).real (Iio s)-1/2)-s*q| ≤ ε := by
  let f := fun n s => r n*((μ n).real (Iic s)-1/2)
  have h0 (n) : 2*(μ n).real (Iio 0)+(μ n).real {0}=1 := by
    have h := cdf_symm (μ n) (sym n) 0
    rw [neg_zero] at h
    linarith only [h,cdf_endpoint (μ n) 0]
  have hpos (s : ℝ) (hs : 0 ≤ s) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, |f n s-q*s| ≤ η := by
    have hloc : ∀ᶠ n in atTop, |r n*(μ n).real (Icc 0 s)-s*q| ≤ η/2 := by
      rcases hs.eq_or_lt with h | h
      · subst s
        filter_upwards [hatom (η/2) (by positivity)] with n hn
        simpa [abs_of_nonneg (mul_nonneg (hr n) measureReal_nonneg)] using hn 0
      · exact hlocal s h (η/2) (by positivity)
    filter_upwards [hloc,hatom (η/2) (by positivity)] with n hn ha
    have h := cdf_open_add (μ n) 0 s hs
    have iden : f n s-q*s = (r n*(μ n).real (Icc 0 s)-s*q) - r n*(μ n).real {0}/2 := by
      dsimp [f]
      nlinarith only [congrArg ((r n)*·) h,congrArg ((r n)*·) (h0 n)]
    rw [iden]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hn).1,ha 0,hη],
      by linarith only [(abs_le.mp hn).2,mul_nonneg (hr n) (measureReal_nonneg (μ := μ n) (s := ({0}:Set ℝ))),hη]⟩
  have hp (s η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, |f n s-q*s| ≤ η := by
    by_cases hs : 0 ≤ s
    · exact hpos s hs η hη
    filter_upwards [hpos (-s) (by linarith) (η/2) (by positivity),hatom (η/2) (by positivity)] with n hn ha
    have iden : f n s-q*s = -(f n (-s)-q*(-s)) + r n*(μ n).real {-s} := by
      dsimp [f]
      nlinarith only [congrArg ((r n)*·) (cdf_symm (μ n) (sym n) s),
        congrArg ((r n)*·) (cdf_endpoint (μ n) (-s))]
    rw [iden]
    have hnon : 0 ≤ r n*(μ n).real {-s} := mul_nonneg (hr n) measureReal_nonneg
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hn).2,hη,hnon],
      by linarith only [(abs_le.mp hn).1,ha (-s)]⟩
  have hmono n : Monotone (f n) := fun x y h => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (measureReal_mono (Iic_subset_Iic.mpr h)) _) (hr n)
  filter_upwards [bounded_monotone_uniform f hmono q hq hp M (ε/2) (by positivity),
    hatom (ε/2) (by positivity)] with n hn ha s hs
  have h := hn s hs
  rw [mul_comm q s] at h
  refine ⟨h.trans (by linarith),?_⟩
  have iden : r n*((μ n).real (Iio s)-1/2)-s*q = f n s-s*q-r n*(μ n).real {s} := by
    dsimp [f]
    nlinarith only [congrArg ((r n)*·) (cdf_endpoint (μ n) s)]
  rw [iden]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,ha s],
    by linarith only [(abs_le.mp h).2,hε,mul_nonneg (hr n) (measureReal_nonneg (μ := μ n) (s := ({s}:Set ℝ)))]⟩

/-- For the actual unnormalized fresh-row payoff Sₙ, both non-strict and
strict pass probabilities have the same first-order expansion, uniformly
over every compact set of thresholds, even when the entries are atomic. -/
theorem halfNormal_projection_pass_rates (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (Vpos : 0 < ∫ x : ℝ, x^2 ∂μ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |sqrt (N n)*v n w.1-sqrt 2*max w.2 0| ∂P n) atTop (𝓝 0))
    (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ M →
      let law := WeightedChar.projectionLaw μ (fun j => sqrt (N n)*v n j)
      let slope := gaussianPDFReal 0 ⟨_,Vpos.le⟩ 0
      |sqrt (N n)*(law.real (Iic s)-1/2)-s*slope| ≤ ε ∧
      |sqrt (N n)*(law.real (Iio s)-1/2)-s*slope| ≤ ε := by
  let r := fun n => sqrt (N n)
  let ν := fun n => WeightedChar.projectionLaw μ (fun j => r n*v n j)
  let q := gaussianPDFReal 0 ⟨_,Vpos.le⟩ 0
  letI (n : ℕ) : IsProbabilityMeasure (ν n) := by
    dsimp [ν,WeightedChar.projectionLaw]
    apply isProbabilityMeasure_map
    apply Measurable.aemeasurable
    fun_prop
  have hr (n) : 0 < r n := sqrt_pos.mpr (by exact_mod_cast hpos n)
  apply central_cdf_of_intervals ν (fun n => projection_symmetric μ sym _) r (fun n => (hr n).le)
    q (gaussianPDFReal_nonneg ..) _ _ M ε hε
  · intro s hs η hη
    filter_upwards [Projection.halfNormal_projection_interval_density μ sym h₂ Vpos N hN hpos v unit
      P idx gauss cost hs η hη] with n hn
    simpa [r,ν,q] using hn 0
  · intro η hη
    filter_upwards [Projection.halfNormal_projection_atoms μ sym h₂ Vpos N hN hpos v unit P idx gauss
      cost η hη] with n hn z
    have he := Projection.dilated_window (WeightedChar.projectionLaw μ (v n)) (hr n) z 0
    simp only [Projection.dilate_projectionLaw,FejerSmoothing.intervalMass,add_zero,zero_div,Icc_self] at he
    change r n*(WeightedChar.projectionLaw μ (fun j => r n*v n j)).real {z} ≤ η
    rw [he]
    exact (hn (z/r n)).le

end GameUniqueness.CentralCDF
