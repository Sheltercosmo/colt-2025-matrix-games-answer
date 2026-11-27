import MatrixGames.AuxiliaryRowLaw

/-! The clipped positive energy in the actual auxiliary rows is uniformly
close to one half, in every direction on a finite heavy-coordinate net. -/
namespace GameUniqueness.AuxiliaryRowEnergy
open MeasureTheory ProbabilityTheory Real Residual Shape Set
open scoped BigOperators NNReal
variable {J : Type*} [Fintype J]

private theorem clipAbs {D : ℝ} (hD : 0≤D) (x : ℝ) :
    |clip D x ^ 2| ≤ D^2 := by
  have h : 0≤clip D x := le_min hD (le_max_right _ _)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h (min_le_left ..) _

private theorem clip_add {D : ℝ} (hD : 0≤D) (x : ℝ) :
    (clip D x)^2 + (clip D (-x))^2 = (min D |x|)^2 := by
  rcases le_total 0 x with h|h
  · simp [clip,max_eq_left h,max_eq_right (neg_nonpos.mpr h),min_eq_right hD,abs_of_nonneg h]
  · simp [clip,max_eq_right h,max_eq_left (neg_nonneg.mpr h),min_eq_right hD,abs_of_nonpos h]

private theorem tail_point {D : ℝ} (hD : 0<D) (x : ℝ) :
    x^2 ≤ (clip D x)^2 + (clip D (-x))^2 + (24/D^2)*(exp x+exp (-x)) := by
  rw [clip_add hD.le]
  by_cases h : |x| ≤ D
  · rw [min_eq_right h,sq_abs]; exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_left (le_of_not_ge h)]
  have hd : D^2 ≤ |x|^2 := pow_le_pow_left₀ hD.le (le_of_not_ge h) _
  have bd := mul_le_mul_of_nonneg_right hd (sq_nonneg x)
  rw [sq_abs] at bd
  have h₄ := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat] at h₄
  have et : exp |x| ≤ exp x+exp (-x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; linarith [exp_pos (-x)]
    · rw [abs_of_nonpos h]; linarith [exp_pos x]
  have h₄' : |x|^4=x^4 := by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [h₄'] at h₄
  have sub : x^2 ≤ (24/D^2)*(exp x+exp (-x)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hD)]
    nlinarith only [bd,h₄,et]
  linarith [sq_nonneg D]

private theorem clipped_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hm : Measurable Z) {D : ℝ} (d : 0≤D) :
    Integrable (fun ω => (clip D (Z ω))^2) P := by
  apply (integrable_const (D^2)).mono' (((measurable_const.min (hm.max measurable_const)).pow_const 2).aestronglyMeasurable)
  exact .of_forall fun ω => clipAbs d _

theorem mean_energy (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun t : ℝ => -t) (ν j) (ν j))
    (L : ∀ j, MemLp id 2 (ν j)) (cent : ∀ j, ∫ x : ℝ, x ∂ν j = 0)
    (var : ∀ j, ∫ x : ℝ, x^2 ∂ν j = 1)
    {b : ℝ≥0} (sg : ∀ j, HasSubgaussianMGF id b (ν j)) (w : J → ℝ)
    (hu : energy w=1) {D : ℝ} (hd : 0<D) :
    1/2-(24/D^2)*exp ((b:ℝ)/2) ≤ ∫ r, (clip D (dot r w))^2 ∂Measure.pi ν := by
  let P := Measure.pi ν
  let Z := fun r : J → ℝ => dot r w
  let F := fun x : ℝ => (clip D x)^2
  have mf : Measurable F := by unfold F clip; fun_prop
  have mz : Measurable Z := by unfold Z dot; fun_prop
  have hi := clipped_int P Z mz hd.le
  have hn := clipped_int P (fun r => -Z r) mz.neg hd.le
  have mp := product_symmetric ν sym
  have eqf : (∫ r, F (-Z r) ∂P) = ∫ r, F (Z r) ∂P := by
    have H := integral_map (μ := P) (f := F ∘ Z) mp.measurable.aemeasurable (mf.comp mz).aestronglyMeasurable
    rw [mp.map_eq] at H
    simpa [Function.comp_def,Z,dot,neg_mul,Finset.sum_neg_distrib] using H.symm
  have H := product_second ν L cent var w
  have s := linear_subgaussian ν sg w hu
  have ep : Integrable (fun r => exp (Z r)) P := by simpa [Z] using s.integrable_exp_mul 1
  have en : Integrable (fun r => exp (-Z r)) P := by simpa [Z] using s.integrable_exp_mul (-1)
  have e₁ : (∫ r, exp (Z r) ∂P) ≤ exp ((b:ℝ)/2) := by simpa [Z,mgf] using s.mgf_le 1
  have e₂ : (∫ r, exp (-Z r) ∂P) ≤ exp ((b:ℝ)/2) := by simpa [Z,mgf] using s.mgf_le (-1)
  have bound := integral_mono (μ := P) H.1.integrable_sq ((hi.add hn).add ((ep.add en).const_mul (24/D^2)))
    (fun r => tail_point hd (Z r))
  simp only [Pi.add_apply] at bound
  rw [integral_add (f := fun r => (clip D (Z r))^2 + (clip D (-Z r))^2)
    (g := fun r => (24/D^2)*(exp (Z r)+exp (-Z r))) (hi.add hn) ((ep.add en).const_mul _),
    integral_add hi hn,integral_const_mul,integral_add ep en] at bound
  change (∫ r, (dot r w)^2 ∂P) ≤ (∫ r, F (Z r) ∂P)+(∫ r,F (-Z r) ∂P)+_ at bound
  rw [H.2,hu,eqf] at bound
  have k : 0 ≤ 24/D^2 := by positivity
  nlinarith only [bound,mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) k]

/-- Lower deviations of a clipped, bounded row statistic for arbitrary iid rows. -/
theorem loss_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (mz : Measurable Z) (n : ℕ) (hn : 0<n) {D a gap : ℝ} (hd : 0<D)
    (hgap : 0≤gap) (avg : a+gap ≤ ∫ r, (clip D (Z r))^2 ∂P) :
    (Measure.pi fun _ : Fin n => P).real
      {A | (∑ i, (clip D (Z (A i)))^2) ≤ n*a} ≤ exp (-(n:ℝ)*gap^2/(2*D^4)) := by
  let f := fun r => (clip D (Z r))^2
  let μ := Measure.pi fun _ : Fin n => P
  let g := fun A : Fin n → Ω => -(∑ i, f (A i))
  have mf : Measurable f := (measurable_const.min (mz.max measurable_const)).pow_const 2
  have mg : Measurable g := (Finset.measurable_sum _ (fun i _ => mf.comp (measurable_pi_apply i))).neg
  have fn (x) : 0≤f x := sq_nonneg _
  have fb (x) : f x ≤ D^2 := (le_abs_self _).trans (clipAbs hd.le (Z x))
  have bd (A) : |g A| ≤ n*D^2 := by
    rw [show g A = -(∑ i, f (A i)) from rfl,abs_neg,abs_of_nonneg (Finset.sum_nonneg fun i _ => fn _)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => fb (A i))
  have osc (i : Fin n) (x y : Fin n → Ω) (eqn : ∀ j, j≠i → x j=y j) : |g x-g y| ≤ D^2 := by
    rw [show g x-g y=-(∑ j, (f (x j)-f (y j))) by simp [g,Finset.sum_sub_distrib]; ring,abs_neg,
      Finset.sum_eq_single i]
    · exact abs_le.mpr ⟨by linarith [fn (x i),fb (y i)],by linarith [fn (y i),fb (x i)]⟩
    · intro j _ hj; simp [eqn j hj]
    · simp
  have fi := clipped_int P Z mz hd.le
  have expg : (∫ A, g A ∂μ) = -(n*(∫ r, f r ∂P)) := by
    change (∫ A, -(∑ i, f (A i)) ∂μ) = _
    rw [integral_neg,integral_finset_sum (f := fun i (A : Fin n → Ω) => f (A i)) _ (fun i _ =>
      ((iid_coordinate P i).integrable_comp mf.aestronglyMeasurable).2 fi)]
    have id (i : Fin n) : (∫ A : Fin n → Ω, f (A i) ∂μ)=∫ r, f r ∂P := by
      have H := integral_map (f := f) (μ := μ) (measurable_pi_apply i).aemeasurable mf.aestronglyMeasurable
      rw [(iid_coordinate P i).map_eq] at H; exact H.symm
    change -(∑ i : Fin n, ∫ A : Fin n → Ω, f (A i) ∂μ) = _
    simp only [id,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have H := BoundedDifferences.iid_upper_tail P g _ (D^2) (sq_pos_of_pos hd) mg bd osc
    (ε := n*gap) (by positivity)
  have incl : {A : Fin n → Ω | (∑ i, (clip D (Z (A i)))^2) ≤ n*a} ⊆
      {A | (n:ℝ)*gap ≤ g A - ∫ B, g B ∂μ} := by
    intro A h
    change (n:ℝ)*gap ≤ g A - ∫ B, g B ∂μ
    rw [expg]; dsimp only [g]
    change (∑ i, f (A i)) ≤ (n:ℝ)*a at h
    linarith only [h,mul_le_mul_of_nonneg_left avg (Nat.cast_nonneg n)]
  apply (measureReal_mono (μ := μ) incl).trans (H.trans_eq ?_)
  congr 1
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- A net for the retained coordinates needs only subexponential cardinality. -/
theorem net_of_means {T : Type*} [Fintype T] (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (w : T → J → ℝ)
    (n : ℕ) (hn : 0<n) {D a gap : ℝ} (hd : 0<D) (hgap : 0≤gap)
    (cal : ∀ t, a+gap ≤ ∫ r, (clip D (dot r (w t)))^2 ∂Measure.pi ν) :
    (Measure.pi fun _ : Fin n => Measure.pi ν).real
      {A | ∃ t, energy (fun i => clip D (dot (A i) (w t))) ≤ n*a} ≤
      Fintype.card T*exp (-(n:ℝ)*gap^2/(2*D^4)) := by
  classical
  let μ := Measure.pi fun _ : Fin n => Measure.pi ν
  let E := fun t => {A : Fin n → J → ℝ | energy (fun i => clip D (dot (A i) (w t))) ≤ n*a}
  have bound (t) : μ.real (E t) ≤ exp (-(n:ℝ)*gap^2/(2*D^4)) :=
    loss_lower (Measure.pi ν) (fun r => dot r (w t)) (by unfold dot; fun_prop) n hn hd hgap
      (cal t)
  have cov : {A : Fin n → J → ℝ | ∃ t, energy (fun i => clip D (dot (A i) (w t))) ≤ n*a} ⊆
      ⋃ t ∈ (Finset.univ : Finset T), E t := by
    rintro A ⟨t,ht⟩; exact mem_iUnion₂.mpr ⟨t,Finset.mem_univ _,ht⟩
  letI : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.pi_univ]⟩
  apply (measureReal_mono (μ := μ) cov).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => bound t)

theorem actual_net_energy {T : Type*} [Fintype T] (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun t : ℝ => -t) (ν j) (ν j))
    (L : ∀ j, MemLp id 2 (ν j)) (cent : ∀ j, ∫ x : ℝ, x ∂ν j = 0)
    (var : ∀ j, ∫ x : ℝ, x^2 ∂ν j = 1) {b : ℝ≥0}
    (sg : ∀ j, HasSubgaussianMGF id b (ν j)) (w : T → J → ℝ) (hu : ∀ t, energy (w t)=1)
    (n : ℕ) (hn : 0<n) {D a gap : ℝ} (hd : 0<D) (hgap : 0≤gap)
    (cal : a+gap ≤ 1/2-(24/D^2)*exp ((b:ℝ)/2)) :
    (Measure.pi fun _ : Fin n => Measure.pi ν).real
      {A | ∃ t, energy (fun i => clip D (dot (A i) (w t))) ≤ n*a} ≤
      Fintype.card T*exp (-(n:ℝ)*gap^2/(2*D^4)) := by
  exact net_of_means ν w n hn hd hgap fun t => cal.trans (mean_energy ν sym L cent var sg _ (hu t) hd)

end GameUniqueness.AuxiliaryRowEnergy
