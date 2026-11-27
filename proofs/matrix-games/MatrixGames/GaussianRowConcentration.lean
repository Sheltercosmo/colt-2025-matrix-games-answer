import MatrixGames.HeavyCoordinateAuxiliaryLaw

namespace GameUniqueness.GaussianRowEvent
open MeasureTheory ProbabilityTheory Real GaussianCopy Residual Set Filter
open scoped Topology BigOperators NNReal ENNReal

/-- The positive clipped length is bounded below with arbitrarily high
probability and the full row norm is bounded above on the same sample. -/
theorem row_prob {t : ℝ} (ht : 0<t) (ht' : t<sqrt (1/2)) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop,
      (board (Fin (n+1))).real
      {g | t*sqrt (n+1:ℕ) ≤ length₂ (fun i => Shape.clip D (g i)) ∧
        length₂ g ≤ 4*sqrt (n+1:ℕ)} ≥ 3/4 := by
  have hq : t^2<1/2 := by
    have := sq_lt_sq' (by linarith [sqrt_nonneg (1/2:ℝ)] : -sqrt (1/2)<t) ht'
    nlinarith [sq_sqrt (show (0:ℝ)≤1/2 by norm_num)]
  have sg : HasSubgaussianMGF id 1 γ := by
    have mf (s : ℝ) : mgf id γ s = exp (s^2/2) := by
      simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul] using
        (mgf_gaussianReal (μ := 0) (v := 1) (X := id) (Measure.map_id (μ := γ)) s)
    exact ⟨fun s => Integrable.of_integral_ne_zero ((mf s).trans_ne (exp_ne_zero _)),fun s => by simp [mf]⟩
  let g := (1/2-t^2)/4
  have gp : 0<g := by dsimp [g]; linarith
  let D := sqrt (24*exp (1/2)/g)
  have dp : 0<D := by dsimp [D]; positivity
  have dsq : D^2=24*exp (1/2)/g := sq_sqrt (by positivity)
  have mf := AuxiliaryRowEnergy.mean_energy (J := Unit) (fun _ => γ)
    (fun _ => GaussianBridge.gaussian_neg) (fun _ => Gordon.gamma_three.mono_exponent (by norm_num))
    (fun _ => Gordon.gamma_zero) (fun _ => GaussianBridge.gaussian_second.2) (fun _ => sg)
    (fun _ => 1) (by simp [energy]) dp
  have one := Residual.iid_coordinate γ (I := Unit) ()
  have map := integral_map (μ := board Unit) (f := fun x : ℝ => (Shape.clip D x)^2)
    one.measurable.aemeasurable (by apply Measurable.aestronglyMeasurable; unfold Shape.clip; fun_prop)
  rw [one.map_eq] at map
  simp only [dot,Fintype.sum_unique,mul_one,NNReal.coe_one] at mf
  have avg : t^2+g ≤ ∫ x : ℝ, (Shape.clip D x)^2 ∂γ := by
    rw [map]
    have ratio : (24/D^2)*exp (1/2)=g := by rw [dsq]; field_simp; ring
    rw [ratio] at mf
    dsimp [g] at mf ⊢
    linarith
  let e := g^2/(2*D^4)
  have ep : 0<e := by dsimp [e]; positivity
  have grow := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const ep
  have decay : Tendsto (fun n : ℕ => exp (-((n+1:ℕ):ℝ)*e)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  refine ⟨D,dp,?_⟩
  filter_upwards [decay.eventually_le_const (by norm_num : (0:ℝ)<1/8)] with n dec
  let N := n+1
  let P := board (Fin N)
  letI : IsProbabilityMeasure P := ⟨by simp [P,board,Measure.pi_univ]⟩
  have Np : 0<(N:ℝ) := by dsimp [N]; positivity
  have low := AuxiliaryRowEnergy.loss_lower γ id measurable_id N (Nat.succ_pos n) dp gp.le avg
  have hi (i : Fin N) : Integrable (fun z : Fin N → ℝ => (z i)^2) P :=
    ((Gordon.gamma_three.mono_exponent (show (2:ℝ≥0∞) ≤ 3 by norm_num)).comp_measurePreserving (iid_coordinate γ i)).integrable_sq
  have sqi (i : Fin N) : (∫ z : Fin N → ℝ, (z i)^2 ∂P)=1 := by
    have p := integral_map (μ := P) (f := fun x : ℝ => x^2) (measurable_pi_apply i).aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable
    rw [(iid_coordinate γ i).map_eq] at p
    exact p.symm.trans GaussianBridge.gaussian_second.2
  have mean : (∫ z : Fin N → ℝ, energy z ∂P)=N := by
    unfold energy; rw [integral_finset_sum _ (fun i _ => hi i)]
    simp only [sqi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have upper := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := energy)
    (ae_of_all _ fun z => Finset.sum_nonneg (fun i _ => sq_nonneg (z i)))
    (integrable_finset_sum _ (fun i _ => hi i)) (16*N)
  rw [mean] at upper
  have ub : P.real {z | 16*(N:ℝ) ≤ energy z} ≤ 1/16 := by
    apply (le_of_mul_le_mul_left (a := 16*(N:ℝ)) ?_ (by positivity))
    linarith only [upper]
  let E := {z : Fin N → ℝ | t*sqrt N ≤ length₂ (fun i => Shape.clip D (z i)) ∧ length₂ z≤4*sqrt N}
  have mE : MeasurableSet E := by
    have l : Measurable (fun z : Fin N → ℝ => length₂ (fun i => Shape.clip D (z i))) := by
      unfold length₂ energy Shape.clip; fun_prop
    have u : Measurable (length₂ : (Fin N → ℝ) → ℝ) := by unfold length₂ energy; fun_prop
    exact (measurableSet_le (measurable_const (a := t*sqrt N)) l).inter
      (measurableSet_le u (measurable_const (a := 4*sqrt N)))
  have inc : Eᶜ ⊆ {z | (∑ i, (Shape.clip D (z i))^2) ≤ N*t^2} ∪ {z | 16*(N:ℝ) ≤ energy z} := by
    intro z hz
    change ¬(_ ∧ _) at hz
    by_cases h : t*sqrt N ≤ length₂ (fun i => Shape.clip D (z i))
    · right
      have bad : 4*sqrt N ≤ length₂ z := le_of_not_ge fun u => hz ⟨h,u⟩
      have sqb := pow_le_pow_left₀ (by positivity) bad 2
      rw [AuxiliaryRowEnergy.length_sq,mul_pow,sq_sqrt Np.le] at sqb
      norm_num at sqb; exact sqb
    · left
      have sqb := pow_le_pow_left₀ (sqrt_nonneg _) (le_of_not_ge h) 2
      change (length₂ _)^2 ≤ _ at sqb
      rw [AuxiliaryRowEnergy.length_sq,mul_pow,sq_sqrt Np.le,mul_comm] at sqb
      exact sqb
  have prob := (measureReal_mono (μ := P) inc).trans ((measureReal_union_le _ _).trans (add_le_add low ub))
  rw [measureReal_compl mE,measureReal_univ_eq_one] at prob
  change exp (-(N:ℝ)*e) ≤ _ at dec
  have eqn : -(N:ℝ)*g^2/(2*D^4) = -N*e := by dsimp [e]; ring
  rw [eqn] at prob
  change 3/4 ≤ P.real E
  linarith

end GameUniqueness.GaussianRowEvent
