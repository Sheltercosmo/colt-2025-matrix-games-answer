import MatrixGames.HeavyCoordinateAuxiliaryLaw
import MatrixGames.SubgaussianPayoffBounds

namespace GameUniqueness.CoupledClipping
open MeasureTheory ProbabilityTheory Set Real Shape Residual AuxiliaryRowEnergy GaussianCopy
open scoped BigOperators NNReal
variable {J : Type*} [Fintype J]

/-- This cutoff describes one mixed row simultaneously in every finite
dimension. The Gaussian coordinate has the same law in both approximations. -/
def calibrated (ν : Measure ℝ) (q D : ℝ) := ∀ (J : Type) [Fintype J],
  ∀ w : Option J → ℝ, energy w=1 →
    q ≤ ∫ r, (clip D (dot r w))^2 ∂Measure.pi (mixedLaw (J:=J) ν)

private theorem point {u : ℝ} (hu : 0<u) (D x y : ℝ) (hd : 0≤D) :
    (clip D y)^2 ≤ (1+u)*(clip D x)^2 + (1+1/u)*(x-y)^2 := by
  let s := clip D x
  let t := clip D y
  have hs : 0≤s := le_min hd (le_max_right ..)
  have ht : 0≤t := le_min hd (le_max_right ..)
  have d : t≤s+|x-y| := by
    have h := (le_abs_self (t-s)).trans (clip_lipschitz D y x)
    rw [abs_sub_comm y x] at h; linarith
  have p := pow_le_pow_left₀ ht d 2
  have g : 2*s*|x-y| ≤ u*s^2 + |x-y|^2/u := by
    apply le_of_mul_le_mul_right _ hu
    have h := sq_nonneg (u*s-|x-y|)
    rw [sub_sq,sq_abs] at h
    field_simp; nlinarith only [h]
  simp only [add_sq,sq_abs] at p g
  dsimp only [s,t] at *
  rw [div_eq_mul_inv] at g
  rw [one_div]; nlinarith only [p,g]

private theorem clip_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) {D : ℝ} (hD : 0≤D) :
    Integrable (fun r => (clip D (Z r))^2) P := by
  apply (integrable_const (D^2)).mono' (Measurable.aestronglyMeasurable
    ((measurable_const.min (hZ.max measurable_const)).pow_const 2))
  exact .of_forall fun r => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min hD (le_max_right ..)) (min_le_left ..) 2

theorem integrals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) {D u : ℝ} (hD : 0≤D) (hu : 0<u)
    (hi : Integrable (fun r => (X r-Y r)^2) P) :
    (∫ r, (clip D (Y r))^2 ∂P) ≤ (1+u)*(∫ r, (clip D (X r))^2 ∂P) +
      (1+1/u)*(∫ r, (X r-Y r)^2 ∂P) := by
  have i1 := (clip_int P X hX hD).const_mul (1+u)
  have i2 := hi.const_mul (1+1/u)
  have h := integral_mono (clip_int P Y hY hD) (i1.add i2) (fun r => point hu D (X r) (Y r) hD)
  simpa only [Pi.add_apply,integral_add i1 i2,integral_const_mul] using h

private theorem mixed_row (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (fun z : (J → ℝ)×ℝ => AuxiliaryRowEnergy.pack z.2 (fun j => f (z.1 j)))
      ((Measure.pi fun _ : J => μ).prod γ) (Measure.pi (mixedLaw (J:=J) (μ.map f))) := by
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option J => ℝ)).symm
  let ν := μ.map f
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hf.aemeasurable
  have pe : MeasurePreserving e ((Measure.pi fun _ : J => ν).prod γ) (Measure.pi (mixedLaw ν)) :=
    ⟨e.measurable,Measure.pi_map_piOptionEquivProd (mixedLaw (J:=J) ν)⟩
  have mp := measurePreserving_pi (fun _ : J => μ) (fun _ : J => ν)
    (fun _ => (show MeasurePreserving f μ ν from ⟨hf,rfl⟩))
  convert pe.comp (mp.prod (MeasurePreserving.id γ)) using 1
  funext z j; cases j <;> rfl

/-- A different variance-one approximation of the same cell inherits the
same row cutoff, with loss depending on the coupling's L² error alone. -/
theorem compare (μ : Measure ℝ) [IsProbabilityMeasure μ] (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hdiff : MemLp (fun x => f x-g x) 2 μ) (cent : ∫ x, f x-g x ∂μ=0)
    {q q' D u τ : ℝ} (hD : 0≤D) (hu : 0<u) (hτ : ∫ x, (f x-g x)^2 ∂μ ≤ τ)
    (ref : calibrated (μ.map g) q' D) (slack : (1+u)*q+(1+1/u)*τ≤q') :
    calibrated (μ.map f) q D := by
  intro J _ w unit
  let P := (Measure.pi fun _ : J => μ).prod γ
  let r (h : ℝ → ℝ) (z : (J → ℝ)×ℝ) := AuxiliaryRowEnergy.pack z.2 (fun j => h (z.1 j))
  let X (h : ℝ → ℝ) (z : (J → ℝ)×ℝ) := dot (r h z) w
  let w' := fun j : J => w (some j)
  let d := fun x => f x-g x
  let ν := μ.map d
  have md : Measurable d := hf.sub hg
  have vd : IsProbabilityMeasure ν := isProbabilityMeasure_map md.aemeasurable
  letI := vd
  have mdp : MeasurePreserving d μ ν := ⟨md,rfl⟩
  have pd : MeasurePreserving (fun z : (J → ℝ)×ℝ => fun j => d (z.1 j)) P (Measure.pi fun _ : J => ν) :=
    (measurePreserving_pi (fun _ : J => μ) _ fun _ => mdp).comp
      (show MeasurePreserving Prod.fst P (Measure.pi fun _ : J => μ) from ⟨measurable_fst,by simp [P]⟩)
  have mm : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have hL : MemLp id 2 ν := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    ((mdp.integrable_comp mm.aestronglyMeasurable).mp hdiff.integrable_sq)
  have mean : ∫ x : ℝ, x ∂ν=0 := (integral_map (f:=id) md.aemeasurable measurable_id.aestronglyMeasurable).trans cent
  have sqr : (∫ x : ℝ, x^2 ∂ν)=∫ x, d x^2 ∂μ := integral_map md.aemeasurable mm.aestronglyMeasurable
  have mz (v : J → ℝ) : Measurable (fun z : J → ℝ => dot z v) := by unfold dot; fun_prop
  have mX (v) (hv : Measurable v) : Measurable (X v) := (by unfold X; exact
    (show Measurable (fun z : Option J → ℝ => dot z w) by unfold dot; fun_prop).comp (mixed_row μ v hv).measurable)
  have eqn z : X f z-X g z = dot (fun j => d (z.1 j)) w' := by
    simp only [X,r,AuxiliaryRowEnergy.pack,d,dot,Fintype.sum_option,sub_mul,Finset.sum_sub_distrib,w']
    ring
  have lp : MemLp (fun z : J → ℝ => dot z w') 2 (Measure.pi fun _ : J => ν) := by
    apply memLp_finset_sum
    intro i _
    simpa only [Function.comp_def,id_eq,mul_comm] using (hL.comp_measurePreserving (iid_coordinate ν i)).const_mul (w' i)
  have vdiff : Integrable (fun z => (X f z-X g z)^2) P := by
    simp_rw [eqn]
    exact (lp.comp_measurePreserving pd).integrable_sq
  have deq : (∫ z, (X f z-X g z)^2 ∂P) ≤ τ := by
    simp_rw [eqn]
    have mp := pd.map_eq
    have H := integral_map (μ:=P) (f:=fun b => (dot b w')^2) pd.measurable.aemeasurable ((mz w').pow_const 2).aestronglyMeasurable
    rw [mp,iid_direction_second ν hL mean w',sqr] at H
    apply H.symm.le.trans
    have en : energy w' ≤ 1 := by
      unfold energy at unit ⊢; rw [Fintype.sum_option] at unit
      dsimp only [w']; linarith only [unit,sq_nonneg (w none)]
    exact ((mul_le_mul_of_nonneg_right en (integral_nonneg fun _ => sq_nonneg _)).trans_eq (one_mul _)).trans hτ
  have pull (v) (hv : Measurable v) : (∫ z, (clip D (X v z))^2 ∂P) =
      ∫ z, (clip D (dot z w))^2 ∂Measure.pi (mixedLaw (μ.map v)) := by
    let m := mixed_row (J:=J) μ v hv
    have H := integral_map (μ:=P) (f:=fun z => (clip D (dot z w))^2) m.measurable.aemeasurable
      ((measurable_const.min ((show Measurable (fun z : Option J → ℝ => dot z w) by unfold dot; fun_prop).max measurable_const)).pow_const 2).aestronglyMeasurable
    rw [m.map_eq] at H; exact H.symm
  have H := integrals P (X f) (X g) (mX _ hf) (mX _ hg) hD hu vdiff
  rw [pull g hg,pull f hf] at H
  apply le_of_mul_le_mul_left _ (show 0<1+u by linarith)
  linarith only [slack,ref J w unit,H,mul_le_mul_of_nonneg_left deq (show 0≤1+1/u by positivity)]

end GameUniqueness.CoupledClipping
