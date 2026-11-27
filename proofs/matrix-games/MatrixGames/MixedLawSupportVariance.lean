import MatrixGames.FluctuationConstants

namespace GameUniqueness.MixedSupportMoments
open MeasureTheory ProbabilityTheory PoissonBridge ActualDeletion ActualSupport Selector
  Filter Set Real FluctuationMoments
open scoped Topology

theorem max_deviation {N : ℕ} (hn : 0<N) (z : Flat N N) :
    |stdSupport z|^2 ≤ 2*N := by
  have hk : (K (readBoard z):ℝ)≤N := by
    exact_mod_cast (show K (readBoard z)≤N by simpa [K] using Finset.card_le_univ (support (p (readBoard z))))
  have hk0 : 0≤(K (readBoard z):ℝ) := Nat.cast_nonneg _
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  rw [sq_abs,stdSupport,div_pow,Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hk0 (sub_nonneg.mpr hk)]

/-- Smoothing can always be chosen to preserve the original support
statistic except on strongly degenerate boards and an arbitrarily small
extra event. No continuity of the selector on degenerate boards is needed. -/
theorem coupled (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (a ε : ℝ) (he : 0<ε) :
    ∃ k : ℕ, let N := n+1
      (cellCoupling μ (Fin N × Fin N)).real {w |
      stdSupport (baseDraw w) ≠ stdSupport (smoothDraw k w)} ≤
      (law μ N N).real (MixedUniqueness.strongBoard N a)ᶜ + ε := by
  let N := n+1
  let P := cellCoupling μ (Fin N × Fin N)
  let Z := (MixedUniqueness.strongBoard N a)ᶜ
  let D := baseDraw ⁻¹' toMeasurable (law μ N N) Z
  let E (k : ℕ) := {w | stdSupport (N:=N) (baseDraw w) ≠ stdSupport (smoothDraw k w)}
  have hD : P.real D=(law μ N N).real Z := by
    change (P (baseDraw ⁻¹' toMeasurable _ Z)).toReal = _
    rw [(baseDraw_preserving μ).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]; rfl
  have hm k : MeasurableSet (E k) := (measurableSet_eq_fun
    ((measurable_stdSupport _).comp (baseDraw_preserving μ).measurable)
    ((measurable_stdSupport _).comp (smoothDraw_preserving μ k).measurable)).compl
  have each w (out : w∉D) : ∀ᶠ k in atTop, w∉E k := by
    let b := baseDraw w
    have wb : b ∈ MixedUniqueness.strongBoard N a := by
      by_contra h; exact out (subset_toMeasurable _ _ h)
    obtain ⟨v₀,p₀,q₀,hu,hp,hq,er,ec,_,_⟩ := wb
    obtain ⟨rfl,rfl,rfl⟩ := eq_of_unique (A := readBoard b) hu hp hq
    filter_upwards [supports_stable hu (smoothDraw_limit w) er ec] with k hk
    have eqn : K (readBoard (smoothDraw k w))=K (readBoard b) := congrArg Finset.card hk.1
    change ¬stdSupport b ≠ stdSupport (smoothDraw k w)
    simp [stdSupport,eqn]
  obtain ⟨k,hk⟩ := (eventual_probability_le P E hm D each he).exists
  rw [hD] at hk
  exact ⟨k,hk⟩

/-- Uniform square-root-scale support tails on the original iid board
for every fixed symmetric law having a positive diffuse component. -/
theorem gaussian_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (AtomicBridge.atomMass μ).toReal < 1) :
    ∃ A>0, ∃ d>0, ∀ n : ℕ, ∀ t>0, (law μ (n+1) (n+1)).real {z | t < |stdSupport z|}
      ≤ A*exp (-d*t^2) := by
  let a := ((AtomicBridge.atomMass μ).toReal+1)/4
  obtain ⟨c,hc,C,hC,rare⟩ := MixedGeneral.exponential_strong μ sym a
    (by dsimp [a]; linarith) (by dsimp [a]; linarith)
  let U := 4*exp (1/4)
  let d := min (1/128) (c/2)
  have hU : 0<U := by dsimp [U]; positivity
  have hd' : 0<d := lt_min (by norm_num) (half_pos hc)
  refine ⟨U+(C+1),by positivity,d,hd',?_⟩
  intro n t ht
  let N := n+1
  let ν := law μ N N
  let S := {z : Flat N N | t < |stdSupport z|}
  have mS : MeasurableSet S := measurableSet_lt measurable_const (measurable_stdSupport _).abs
  by_cases ne : S.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have dim : t^2 ≤ 2*N := (pow_le_pow_left₀ ht.le (le_of_lt hz) 2).trans (max_deviation (Nat.succ_pos _) z)
    let δ := exp (-c*(N:ℝ))
    obtain ⟨k,bnd⟩ := coupled μ n a δ (exp_pos _)
    let P := cellCoupling μ (Fin N × Fin N)
    let E := {w | stdSupport (N:=N) (baseDraw w) ≠ stdSupport (smoothDraw k w)}
    have m₁ := (baseDraw_preserving (I:=Fin N × Fin N) μ).measure_preimage mS.nullMeasurableSet
    have m₂ := (smoothDraw_preserving (I:=Fin N × Fin N) μ k).measure_preimage mS.nullMeasurableSet
    have incl : baseDraw ⁻¹' S ⊆ smoothDraw k ⁻¹' S ∪ E := by
      intro w hw
      by_cases he : w∈E
      · exact Or.inr he
      · apply Or.inl
        change t < |stdSupport (smoothDraw k w)|
        rw [←Classical.not_not.mp he]; exact hw
    have H := (measureReal_mono (μ:=P) incl).trans (measureReal_union_le _ _)
    have bb : P.real E ≤ (C+1)*δ := by
      apply bnd.trans
      linarith only [rare N (Nat.succ_pos n)]
    have ss := support_tail (smoothLaw μ k)
      (SmoothedTightWitness.smoothed_symmetric μ sym _) N (Nat.succ_pos n) t ht
    have hS : P.real (smoothDraw k ⁻¹' S) ≤ U*exp (-(1/128)*t^2) :=
      (congrArg ENNReal.toReal m₂).le.trans ss
    have hr : δ ≤ exp (-d*t^2) := by
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (min_le_right (1/128:ℝ) (c/2)) (sq_nonneg t)
      nlinarith only [h,mul_le_mul_of_nonneg_left dim hc.le]
    have hL : exp (-(1/128)*t^2) ≤ exp (-d*t^2) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (sq_nonneg _))
    have H' := ((congrArg ENNReal.toReal m₁).symm.le.trans H).trans (add_le_add
      (hS.trans (mul_le_mul_of_nonneg_left hL hU.le)) (bb.trans (mul_le_mul_of_nonneg_left hr (by positivity))))
    exact H'.trans_eq (add_mul ..).symm
  · change ν.real S ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp ne,measureReal_empty]; positivity

theorem variance_of_joint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (AtomicBridge.atomMass μ).toReal < 1)
    (σ : ℝ) (joint : Tendsto (fun n : ℕ => JointGameLimit.pairLaw μ (n+1) σ) atTop (𝓝 JointGameLimit.target)) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
        (law μ (n+1) (n+1)) / (n+1:ℕ)) atTop (𝓝 (1/8)) := by
  obtain ⟨A,hA,d,hd',tail⟩ := gaussian_tail μ sym hd
  have h4 n := fourth_of_tail μ (n+1) hA.le hd' (tail n)
  exact (support_moments_of_fourth μ _ h4 (support_weak_of_joint μ σ joint)).elim (variance_of_moments μ)

end GameUniqueness.MixedSupportMoments
