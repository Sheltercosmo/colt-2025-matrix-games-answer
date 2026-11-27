import MatrixGames.EquilibriumCertificates.BoundedStoppingRecords

/-! The distribution of a stopped Gaussian record under fixed and random channel shifts. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.StoppedRecord
open MeasureTheory ProbabilityTheory Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators
noncomputable section
variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Record (T : ℕ) := Fin (T+1)×Past

def reference (P : Rule n m) (A : Fin n→Fin m→ℝ) (T : ℕ) := (law (gaussianCells A)).map (observed P T)
instance reference_probability (P : Rule n m) (A : Fin n→Fin m→ℝ) (T : ℕ) : IsProbabilityMeasure (reference P A T) :=
  isProbabilityMeasure_map (observed_m P T).aemeasurable

def ratio (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ)
    (z : (ι→ℝ)×Record T) := ENNReal.ofReal (recordLikelihood z.1 (gaussianRecord P A ch z.2.1 z.2.2))

theorem ratio_m (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ) : Measurable (ratio P A ch T) := by
  let f := fun z : ((ι→ℝ)×Past)×Fin (T+1) =>
    ENNReal.ofReal (recordLikelihood z.1.1 (gaussianRecord P A ch z.2 z.1.2))
  have mf : Measurable f := measurable_from_prod_countable fun i => ENNReal.measurable_ofReal.comp (record_joint P A ch i)
  exact mf.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd))

theorem shifted_test (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ) (θ : ι→ℝ)
    (f : Record T→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z,f z ∂reference P (shiftedBoard A ch θ) T) =
    ∫⁻ z,ratio P A ch T (θ,z)*f z ∂reference P A T := by
  have mr : Measurable (fun z : Record T => ratio P A ch T (θ,z)) :=
    (ratio_m P A ch T).comp (measurable_const.prodMk measurable_id)
  unfold reference
  rw [lintegral_map mf (observed_m P T),lintegral_map (mr.mul mf) (observed_m P T)]
  rw [integrate P T _ f mf,integrate P T _ _ (mr.mul mf)]
  apply Finset.sum_congr rfl; intro i _
  let g := (layer P T i).indicator (fun h => f (i,h))
  have mg : Measurable g := (mf.comp (measurable_const.prodMk measurable_id)).indicator (layer_m P T i)
  rw [gaussian_stage_change P A ch θ i g mg]
  apply lintegral_congr; intro ω
  by_cases incl : atStage P ω i ∈ layer P T i <;> simp [g,ratio,Set.indicator,incl]

/-- Observable probabilities of an arbitrary prior over shifts agree with its explicit density. -/
theorem mixture_test {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
    (shift : Z→ι→ℝ) (ms : Measurable shift) (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ)
    (f : Record T→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ v,∫⁻ z,f z ∂reference P (shiftedBoard A ch (shift v)) T ∂ν) =
      ∫⁻ z,(∫⁻ v,ratio P A ch T (shift v,z) ∂ν)*f z ∂reference P A T := by
  simp_rw [shifted_test P A ch T _ f mf]
  have mj : Measurable (Function.uncurry (fun (v : Z) (z : Record T) => ratio P A ch T (shift v,z)*f z)) :=
    ((ratio_m P A ch T).comp ((ms.comp measurable_fst).prodMk measurable_snd)).mul (mf.comp measurable_snd)
  rw [lintegral_lintegral_swap mj.aemeasurable]
  apply lintegral_congr; intro z
  exact lintegral_mul_const _ ((ratio_m P A ch T).comp (ms.prodMk measurable_const))

def channel (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (h : ℝ) (T : ℕ) (i : ι)
    (z : Record T) : ℝ :=
  let xs := gaussianRecord P A ch z.1 z.2
  spikeSlabEvidence h (recordCount xs i) (recordSum xs i)

def product (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (h : ℝ) (T : ℕ)
    (z : Record T) : ℝ := ∏ i,channel P A ch h T i z

private def monoShift (i : ι) (v : ℝ) (j : ι) := if i=j then v else 0

private theorem mono_m (i : ι) : Measurable (monoShift i) := by
  apply measurable_pi_lambda _; intro j
  by_cases e : i=j <;> simp [monoShift,e,measurable_id,measurable_const] <;> exact measurable_id

private theorem single_integral (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ)
    {h : ℝ} (hh : 0<h) (i : ι) (z : Record T) :
    (∫⁻ v,ratio P A ch T (monoShift i v,z) ∂gaussianShiftPrior h) = ENNReal.ofReal (channel P A ch h T i z) := by
  classical
  let xs := gaussianRecord P A ch z.1 z.2
  have eq (v : ℝ) : recordLikelihood (monoShift i v) xs = Real.exp (v*recordSum xs i-(recordCount xs i:ℝ)*v^2/2) := by
    rw [recordLikelihood_factorizes,Finset.prod_eq_single i]
    · simp [monoShift]
    · intro j _ ne; simp [monoShift,Ne.symm ne]
    · simp
  have id := gaussianShiftPrior_evidence h hh (recordCount xs i) (recordSum xs i) (no_data_zero_sum xs i)
  have hi := Integrable.of_integral_ne_zero (id.trans_ne (spikeSlab_pos h hh _ _).ne')
  rw [←show ENNReal.ofReal (∫ v,Real.exp (v*recordSum xs i-(recordCount xs i:ℝ)*v^2/2) ∂gaussianShiftPrior h) =
       ENNReal.ofReal (channel P A ch h T i z) from congrArg _ id,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact lintegral_congr (fun v => congrArg ENNReal.ofReal (eq v))

theorem channel_m (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ)
    {h : ℝ} (hh : 0<h) (i : ι) : Measurable (channel P A ch h T i) := by
  haveI := gaussianShiftPrior_probability h hh
  have m := ((ratio_m P A ch T).comp (((mono_m i).comp measurable_fst).prodMk measurable_snd)).lintegral_prod_left' (μ:=gaussianShiftPrior h)
  change Measurable (fun z : Record T => ∫⁻ v,ratio P A ch T (monoShift i v,z) ∂gaussianShiftPrior h) at m
  simp_rw [single_integral P A ch T hh i] at m
  have eq (z) : (ENNReal.ofReal (channel P A ch h T i z)).toReal=channel P A ch h T i z :=
    ENNReal.toReal_ofReal (spikeSlab_pos _ hh _ _).le
  simpa only [Function.comp_def,eq] using ENNReal.measurable_toReal.comp m

theorem channel_one (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ)
    {h : ℝ} (hh : 0<h) (i : ι) :
    (∫⁻ z,ENNReal.ofReal (channel P A ch h T i z) ∂reference P A T)=1 := by
  haveI := gaussianShiftPrior_probability h hh
  have eq := mixture_test (gaussianShiftPrior h) (monoShift i) (mono_m i) P A ch T (fun _ => 1) measurable_const
  simpa only [single_integral P A ch T hh i,lintegral_const,measure_univ,mul_one,one_mul] using eq.symm

theorem product_test (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ)
    {h : ℝ} (hh : 0<h) (f : Record T→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ θ,∫⁻ z,f z ∂reference P (shiftedBoard A ch θ) T ∂Measure.pi fun _ : ι => gaussianShiftPrior h) =
    ∫⁻ z,ENNReal.ofReal (product P A ch h T z)*f z ∂reference P A T := by
  haveI := gaussianShiftPrior_probability h hh
  refine (mixture_test (Measure.pi fun _ : ι => gaussianShiftPrior h) id measurable_id P A ch T f mf).trans ?_
  apply lintegral_congr; intro z; congr 1
  let xs := gaussianRecord P A ch z.1 z.2
  have H := spikeSlab_recordLikelihood h hh xs
  have hi := Integrable.of_integral_ne_zero (H.trans_ne
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (spikeSlab_pos _ hh _ _).ne')))
  have pos (θ : ι→ℝ) : 0≤recordLikelihood θ xs := by rw [recordLikelihood_factorizes]; positivity
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ pos)).symm.trans (congrArg ENNReal.ofReal H)

theorem product_one (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (T : ℕ)
    {h : ℝ} (hh : 0<h) : (∫⁻ z,ENNReal.ofReal (product P A ch h T z) ∂reference P A T)=1 := by
  haveI := gaussianShiftPrior_probability h hh
  simpa only [lintegral_const,measure_univ,mul_one,one_mul] using (product_test P A ch T hh (fun _ => 1) measurable_const).symm

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.StoppedRecord
