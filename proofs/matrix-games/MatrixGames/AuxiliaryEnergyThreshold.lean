import MatrixGames.HeavyCoordinateAuxiliaryGain

namespace GameUniqueness.HeavyAuxiliaryGain
open MeasureTheory ProbabilityTheory Real Residual GaussianCopy AuxiliaryRowEnergy Set Filter
open scoped BigOperators Topology

/-- The mean hypothesis only concerns one row. Neither concentration nor
uniformity over the optimizer on a realized random matrix is an input. -/
theorem calibrated_cut (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : MemLp id 2 μ)
    (var : ∫ x : ℝ,x^2 ∂μ=1) {t q D : ℝ} (htq : t^2<q) (hd : 0<D)
    (avg : ∀ (J : Type) [Fintype J], ∀ w : Option J → ℝ, energy w=1 →
      q ≤ ∫ r, (Shape.clip D (dot r w))^2 ∂Measure.pi (mixedLaw μ)) :
    Cut μ t D := by
  obtain ⟨c,hc,bound⟩ := eventual_fixed (q := t^2) (A := q) htq hd
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have dc := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (grow.atTop_mul_const hc))
  have frac := (tendsto_inv_atTop_zero.comp grow).const_mul 2
  have vanish : Tendsto (fun n : ℕ => exp (-((n+1:ℕ):ℝ)*c)+2/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,div_eq_mul_inv,mul_zero,add_zero] using dc.add frac
  filter_upwards [(tendsto_add_atTop_nat 1).eventually bound,vanish.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with n en p
  intro H card
  let N := n+1
  let ν := mixedLaw (J := ↥H) μ
  have hh := en (Option ↥H) (by simpa using add_le_add_right card 1) ν
    (fun j => by cases j with | none => exact Gordon.gamma_three.mono_exponent (by norm_num) | some _ => exact L)
    (fun j => by cases j with | none => exact GaussianBridge.gaussian_second.2 | some _ => exact var) (avg ↥H)
  let E := {A : Fin N → Option ↥H → ℝ | ∃ w, energy w=1 ∧
    energy (fun i => Shape.clip D (dot (A i) w)) ≤ N*t^2}
  let f := fun z : (Fin N × ↥H → ℝ) × (Fin N ⊕ ↥Hᶜ → ℝ) =>
    fun i => pack (z.2 (.inl i)) (fun j => z.1 (i,j))
  let P := (Measure.pi fun _ : Fin N × ↥H => μ).prod (board (Fin N ⊕ ↥Hᶜ))
  letI : IsProbabilityMeasure P := ⟨by
    dsimp only [P]
    rw [←Set.univ_prod_univ,Measure.prod_prod]
    simp [Measure.pi_univ,board]⟩
  letI : IsProbabilityMeasure (Measure.pi fun _ : Fin N => Measure.pi (mixedLaw (J := ↥H) μ)) :=
    ⟨by simp [Measure.pi_univ]⟩
  have mp := mixed_board μ (Fin N) ↥H ↥Hᶜ
  have le := Measure.le_map_apply (μ := P) (f := f) mp.measurable.aemeasurable E
  rw [mp.map_eq] at le
  apply (measureReal_mono (μ := P) (s₂ := f ⁻¹' E) ?_).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) le).trans (hh.trans p))
  rintro z ⟨x,hx,l⟩
  refine ⟨_,heavy_unit H x hx,?_⟩
  have sqh := pow_le_pow_left₀ (sqrt_nonneg _) l 2
  change (length₂ _)^2 ≤ _ at sqh
  rw [length_sq,mul_pow,sq_sqrt (Nat.cast_nonneg N),mul_comm] at sqh
  change energy (fun i => Shape.clip D (dot (f z i) _)) ≤ _
  simpa only [f,pack_score] using sqh
end GameUniqueness.HeavyAuxiliaryGain
