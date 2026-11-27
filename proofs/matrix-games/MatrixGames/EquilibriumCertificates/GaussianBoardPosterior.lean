import MatrixGames.EquilibriumCertificates.AdaptiveGaussianPosterior
import MatrixGames.EquilibriumCertificates.PayoffScaleEquivariance

/-! # An independent Gaussian board behind an adaptive observation record

Every latent channel starts with a centered normal prior of positive
variance. Any measurable adaptive rule with unit Gaussian feedback has,
after a fixed number of observations, the product of explicitly updated
normal laws as its conditional distribution of the hidden shifts. Choosing
one channel per cell gives a board with independent Gaussian entries. -/

namespace MatrixGames.EquilibriumCertificates
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalRecordEvidence (v : ℝ≥0) (xs : List (ι×ℝ)) :=
  ∏ i, channelEvidence v (recordCount xs i) (recordSum xs i)

def channelPosterior (v : ℝ≥0) (k : ℕ) (z : ℝ) :=
  gaussianReal ((channelPosteriorVariance v k : ℝ)*z) (channelPosteriorVariance v k)

def normalRecordPosterior (v : ℝ≥0) (xs : List (ι×ℝ)) : Measure (ι→ℝ) :=
  Measure.pi fun i => channelPosterior v (recordCount xs i) (recordSum xs i)

private theorem channelEvidence_positive (v : ℝ≥0) (k : ℕ) (z : ℝ) : 0<channelEvidence v k z := by
  unfold channelEvidence; positivity

private theorem normal_update (v : ℝ≥0) (hv : v≠0) (k : ℕ) (z : ℝ) :
    channelPosterior v k z=(gaussianReal 0 v).withDensity
      (fun a => ENNReal.ofReal (exp (a*z-(k:ℝ)*a^2/2)/channelEvidence v k z)) := by
  have vp : channelPosteriorVariance v k≠0 := div_ne_zero hv (by positivity)
  have ep := channelEvidence_positive v k z
  rw [channelPosterior,gaussianReal_of_var_ne_zero _ vp,gaussianReal_of_var_ne_zero _ hv,
    ←withDensity_mul volume (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext a
  change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
  rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  rw [mul_div_assoc',eq_div_iff ep.ne']
  simpa [mul_comm] using (gaussianChannel_posterior_density v k hv z a).symm

/-- Density identity on the product of all independent latent channels. -/
theorem normal_record_posterior_eq (v : ℝ≥0) (hv : v≠0) (xs : List (ι×ℝ)) :
    normalRecordPosterior v xs=(Measure.pi fun _ : ι => gaussianReal 0 v).withDensity
      (fun θ => ENNReal.ofReal (recordLikelihood θ xs/normalRecordEvidence v xs)) := by
  let k := recordCount xs
  let z := recordSum xs
  let M := fun i => channelEvidence v (k i) (z i)
  let f := fun i (a : ℝ) => exp (a*z i-(k i:ℝ)*a^2/2)/M i
  haveI (i : ι) : IsProbabilityMeasure (channelPosterior v (k i) (z i)) :=
    inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))
  have fi (i : ι) : Integrable (f i) (gaussianReal 0 v) := by
    have eq := gaussianChannel_integrated_likelihood v (k i) hv (z i)
    exact (Integrable.of_integral_ne_zero (eq.trans_ne (channelEvidence_positive _ _ _).ne')).div_const _
  have fp (i : ι) (a : ℝ) : 0≤f i a := div_nonneg (exp_nonneg _) (channelEvidence_positive _ _ _).le
  change Measure.pi (fun i => channelPosterior v (k i) (z i)) = _
  apply Measure.pi_eq
  intro s hs
  let μ := fun i => (gaussianReal 0 v).restrict (s i)
  have sig (i : ι) : SigmaFinite (μ i) := inferInstanceAs (SigmaFinite ((gaussianReal 0 v).restrict (s i)))
  let spaces := fun i => (⟨μ i⟩ : MeasureSpace ℝ)
  have piInt : Integrable (fun θ : ι→ℝ => ∏ i, f i (θ i)) (Measure.pi μ) :=
    @Integrable.fintype_prod_dep ℝ _ ι _ (fun _ => ℝ) f spaces sig (fun i => (fi i).restrict)
  have product : (∫ θ : ι→ℝ, ∏ i, f i (θ i) ∂Measure.pi μ) = ∏ i, ∫ a, f i a ∂μ i :=
    @integral_fintype_prod_eq_prod ℝ _ ι _ (fun _ => ℝ) f spaces sig
  have density (θ : ι→ℝ) : recordLikelihood θ xs/normalRecordEvidence v xs=∏ i, f i (θ i) := by
    unfold normalRecordEvidence
    rw [recordLikelihood_factorizes,Finset.prod_div_distrib]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  change (∫⁻ θ : ι→ℝ, ENNReal.ofReal (recordLikelihood θ xs/normalRecordEvidence v xs) ∂Measure.pi μ)=_
  simp_rw [density]
  rw [←ofReal_integral_eq_lintegral_ofReal piInt (ae_of_all _ fun θ => Finset.prod_nonneg (fun i _ => fp i (θ i))),
    product,ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fp i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [normal_update v hv,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (fi i).restrict (ae_of_all _ (fp i))

theorem normal_record_posterior_test (v : ℝ≥0) (hv : v≠0) (xs : List (ι×ℝ))
    (g : (ι→ℝ)→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ, ENNReal.ofReal (recordLikelihood θ xs)*g θ ∂Measure.pi fun _ : ι => gaussianReal 0 v) =
      ENNReal.ofReal (normalRecordEvidence v xs) * ∫⁻ θ,g θ ∂normalRecordPosterior v xs := by
  have mp : 0<normalRecordEvidence v xs := Finset.prod_pos (fun _ _ => channelEvidence_positive _ _ _)
  have meas : Measurable (fun θ => ENNReal.ofReal (recordLikelihood θ xs/normalRecordEvidence v xs)) := by
    simp_rw [recordLikelihood_factorizes]; fun_prop
  rw [normal_record_posterior_eq v hv,lintegral_withDensity_eq_lintegral_mul _ meas hg]
  simp only [Pi.mul_apply]
  rw [←lintegral_const_mul _ (meas.mul hg)]
  apply lintegral_congr
  intro θ
  rw [←mul_assoc,←ENNReal.ofReal_mul mp.le,show normalRecordEvidence v xs *
    (recordLikelihood θ xs/normalRecordEvidence v xs)=recordLikelihood θ xs by field_simp]

end
end MatrixGames.EquilibriumCertificates

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators NNReal
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

/-- Joint law of the unknown normal shifts and the actual capped record. For
a distinct channel at each cell this is the posterior of the original board,
even when every query depends on the previously observed data. -/
theorem gaussian_board_stage_posterior (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (v : ℝ≥0) (hv : v≠0) (t : ℕ)
    (g : (ι→ℝ)×Past → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ θ, ∫⁻ ω, g (θ,atStage P ω t) ∂law (gaussianCells (shiftedBoard A channel θ))
      ∂Measure.pi fun _ : ι => gaussianReal 0 v) =
      ∫⁻ ω, ENNReal.ofReal (normalRecordEvidence v (gaussianRecord P A channel t (atStage P ω t))) *
        (∫⁻ θ, g (θ,atStage P ω t) ∂normalRecordPosterior v (gaussianRecord P A channel t (atStage P ω t)))
          ∂law (gaussianCells A) := by
  have pair : Measurable (fun p : (ι→ℝ)×Tape n m => (p.1,atStage P p.2 t)) :=
    measurable_fst.prodMk ((measurable_atStage P t).comp measurable_snd)
  have joint : Measurable (fun p : (ι→ℝ)×Tape n m => ENNReal.ofReal
      (recordLikelihood p.1 (gaussianRecord P A channel t (atStage P p.2 t))) * g (p.1,atStage P p.2 t)) :=
    (ENNReal.measurable_ofReal.comp ((record_joint P A channel t).comp pair)).mul (hg.comp pair)
  refine Eq.trans (lintegral_congr fun θ => gaussian_stage_change P A channel θ t _
    (hg.comp (measurable_const.prodMk measurable_id))) ?_
  rw [lintegral_lintegral_swap joint.aemeasurable]
  exact lintegral_congr fun ω => normal_record_posterior_test v hv _ _
    (hg.comp (measurable_id.prodMk measurable_const))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

namespace MatrixGames.EquilibriumCertificates.NormalProjection
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal
noncomputable section
variable {R C : Type*} [Fintype R] [Fintype C]

def weightedVariance (q : C→ℝ) (v : C→ℝ≥0) : ℝ≥0 :=
  ⟨∑ j,(v j:ℝ)*(q j)^2,sum_nonneg (fun j _ => mul_nonneg (v j).2 (sq_nonneg _))⟩

/-- A fixed linear combination of independent, possibly nonidentically
distributed normal observations is a normal law with its exact variance. -/
theorem normal_projection (a : C→ℝ) (v : C→ℝ≥0) (q : C→ℝ) :
    MeasurePreserving (fun z : C→ℝ => ∑ j,q j*z j)
      (Measure.pi fun j => gaussianReal (a j) (v j))
      (gaussianReal (∑ j, q j*a j) (weightedVariance q v)) := by
  have hm : Measurable (fun z : C→ℝ => ∑ j,q j*z j) := by fun_prop
  refine ⟨hm,Measure.ext_of_charFun (funext fun t => ?_)⟩
  let f := fun j (z : ℝ) => Complex.exp (↑(t*q j*z)*Complex.I)
  have fac (x : C→ℝ) : Complex.exp (↑t*↑(∑ i,q i*x i)*Complex.I)=∏ j,f j (x j) := by
    unfold f
    rw [←Complex.exp_sum]
    congr 1
    push_cast
    simp [mul_sum,sum_mul,mul_assoc]
  have cont : Continuous (fun x : ℝ => Complex.exp (↑t*↑x*Complex.I)) := by fun_prop
  rw [charFun_apply_real,integral_map hm.aemeasurable cont.aestronglyMeasurable]
  simp_rw [fac]
  let μ := fun j => gaussianReal (a j) (v j)
  let spaces := fun j => (⟨μ j⟩ : MeasureSpace ℝ)
  have sig j : SigmaFinite (μ j) := inferInstanceAs (SigmaFinite (gaussianReal _ _))
  have product := @integral_fintype_prod_eq_prod ℂ _ C _ (fun _ => ℝ) f spaces sig
  change (∫ x : C→ℝ,∏ j,f j (x j) ∂Measure.pi μ)=∏ j, ∫ z,f j z ∂μ j at product
  change (∫ x : C→ℝ,∏ j,f j (x j) ∂Measure.pi μ)=_
  rw [product]
  have each j : (∫ z, f j z ∂μ j) = charFun (gaussianReal (a j) (v j)) (t*q j) := by
    simp [μ,charFun_apply_real,f]
  change (∏ j,∫ z,f j z ∂μ j)=_
  simp_rw [each,charFun_gaussianReal]
  rw [←Complex.exp_sum]
  congr 1
  change _ = (t:ℂ)* ↑(∑ j, q j*a j)*Complex.I - ↑(∑ j,(v j:ℝ)*(q j)^2)*(t:ℂ)^2/2
  push_cast
  simp only [mul_sum,sum_mul,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- Coordinates grouped by rows remain independent for nonidentical cell laws. -/
theorem curry_cells (μ : R×C→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun z : R×C→ℝ => fun i j => z (i,j))
      (Measure.pi μ) (Measure.pi fun i => Measure.pi fun j => μ (i,j)) := by
  let e : (R→C→ℝ) ≃ᵐ (R×C→ℝ) := {
    toFun := fun z ij => z ij.1 ij.2
    invFun := fun z i j => z (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    measurable_toFun := measurable_pi_iff.mpr fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j) }
  suffices h : MeasurePreserving e (Measure.pi fun i => Measure.pi fun j => μ (i,j)) (Measure.pi μ) from h.symm
  refine ⟨e.measurable,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have eq : e ⁻¹' Set.univ.pi s=Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left]
    exact ⟨fun h i j => h (i,j),fun h ⟨i,j⟩ => h i j⟩
  rw [eq]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]

/-- Joint law of all row payoffs under the product normal posterior after
fixing the record and the recommended column strategy. -/
theorem row_projection (a : R×C→ℝ) (v : R×C→ℝ≥0) (q : C→ℝ) (b : R→ℝ) :
    MeasurePreserving (fun z : R×C→ℝ => fun i => (∑ j,q j*z (i,j))+b i)
      (Measure.pi fun ij => gaussianReal (a ij) (v ij))
      (Measure.pi fun i => gaussianReal ((∑ j,q j*a (i,j))+b i)
        (weightedVariance q (fun j => v (i,j)))) := by
  have step i := normal_projection (fun j => a (i,j)) (fun j => v (i,j)) q
  have shift i : MeasurePreserving (fun u : ℝ => u+b i)
      (gaussianReal (∑ j,q j*a (i,j)) (weightedVariance q (fun j => v (i,j))))
      (gaussianReal ((∑ j,q j*a (i,j))+b i) (weightedVariance q (fun j => v (i,j)))) :=
    ⟨by fun_prop,gaussianReal_map_add_const _⟩
  exact (measurePreserving_pi _ _ fun i => (shift i).comp (step i)).comp
    (curry_cells (fun ij => gaussianReal (a ij) (v ij)))

end
end MatrixGames.EquilibriumCertificates.NormalProjection

namespace MatrixGames.EquilibriumCertificates.NormalProjection
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal
noncomputable section
variable {R C : Type*} [Fintype R] [Fintype C]

theorem posterior_precision_lower (v : ℝ≥0) (hv : 0<v) (k : C→ℕ) (q : C→ℝ)
    (total : ∑ j,q j=1) :
    1/((Fintype.card C:ℝ)/v+∑j,(k j:ℝ)) ≤
      (weightedVariance q (fun j => channelPosteriorVariance v (k j)):ℝ) := by
  have vp : 0<(v:ℝ) := by exact_mod_cast hv
  let d := fun j => 1/(v:ℝ)+(k j:ℝ)
  have dp j : 0<d j := by dsimp [d]; positivity
  have sd : (∑j,d j)=(Fintype.card C:ℝ)/v + ∑j,(k j:ℝ) := by
    simp [d,sum_add_distrib]; ring
  have cs := sq_sum_div_le_sum_sq_div univ q (fun j _ => dp j)
  rw [total,one_pow,sd] at cs
  refine cs.trans_eq (sum_congr rfl fun j _ => ?_)
  change (q j)^2/(1/(v:ℝ)+k j) = ((v:ℝ)/(1+(k j:ℝ)*v))*(q j)^2
  have dp' : 0<1/(v:ℝ)+k j := dp j
  have den : 0<1+(k j:ℝ)*v := by positivity
  field_simp
  ring

theorem record_row_law [DecidableEq R] [DecidableEq C] (v : ℝ≥0)
    (xs : List ((R×C)×ℝ)) (q : C→ℝ) (b : R→ℝ) :
    let V := fun a => channelPosteriorVariance v (recordCount xs a)
    let M := fun a => (V a:ℝ)*recordSum xs a
    MeasurePreserving (fun z : R×C→ℝ => fun i => (∑ j,q j*z (i,j))+b i)
      (normalRecordPosterior v xs) (Measure.pi fun i =>
        gaussianReal ((∑ j,q j*M (i,j))+b i) (weightedVariance q (fun j => V (i,j)))) := by
  dsimp only
  exact row_projection _ _ _ _

end
end MatrixGames.EquilibriumCertificates.NormalProjection

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real BlockContrast
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators NNReal
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

theorem scaled_gaussian_marginal (η : ℝ) (A : Fin n → Fin m → ℝ) (a : Cell n m) :
    (scaledCells η (gaussianCells A)).marginal a=gaussianReal (η*A a.1 a.2) (sqNN η) := by
  change (gaussianReal (A a.1 a.2) 1).map (η*·)=_
  rw [gaussianReal_map_const_mul,mul_one]; rfl

theorem gaussian_prior_scaled (η : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 v).map (η*·)=gaussianReal 0 (sqNN η*v) := by
  rw [gaussianReal_map_const_mul,mul_zero]; rfl

/-- Exact joint integration for feedback of variance η². With baseline
μ/η and independent shifts of variance (σ/η)², the physical board has
iid entries of mean μ and variance σ². -/
theorem scaled_gaussian_board_stage_posterior (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (channel : Cell n m → ι) (η : ℝ) (v : ℝ≥0) (hv : v≠0) (t : ℕ)
    (g : (ι→ℝ)×Past → ℝ≥0∞) (hg : Measurable g) :
    let Q := scaledRule η P
    (∫⁻ θ, ∫⁻ ω, g (θ,atStage P ω t) ∂law (scaledCells η (gaussianCells (shiftedBoard A channel θ)))
      ∂Measure.pi fun _ : ι => gaussianReal 0 v) =
      ∫⁻ ω, ENNReal.ofReal (normalRecordEvidence v (gaussianRecord Q A channel t (atStage Q ω t))) *
        (∫⁻ θ, g (θ,scalePast η (atStage Q ω t)) ∂normalRecordPosterior v
          (gaussianRecord Q A channel t (atStage Q ω t))) ∂law (gaussianCells A) := by
  let Q := scaledRule η P
  let g' := fun z : (ι→ℝ)×Past => g (z.1,scalePast η z.2)
  have gm : Measurable g' := hg.comp (measurable_fst.prodMk ((measurable_scalePast η).comp measurable_snd))
  refine Eq.trans (lintegral_congr fun θ => ?_) (gaussian_board_stage_posterior Q A channel v hv t g' gm)
  have gmθ : Measurable (fun ω : Tape n m => g (θ,atStage P ω t)) :=
    hg.comp (measurable_const.prodMk (measurable_atStage P t))
  rw [←scaled_law,lintegral_map gmθ (measurable_scaleTape η)]
  exact lintegral_congr fun ω => congrArg (fun h => g (θ,h)) (scaled_stage η P ω t).symm

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
