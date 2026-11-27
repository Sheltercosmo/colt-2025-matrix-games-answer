import MatrixGames.EquilibriumCertificates.StoppedMixtureLikelihood
import MatrixGames.EquilibriumCertificates.ReverseLikelihoodDivergence

/-! Literal relative entropy of the capped first-return law under the Gaussian shift mixture. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.StoppedRecord
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators
noncomputable section
variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_counts (xs : List (ι×ℝ)) : (∑ i,recordCount xs i)=xs.length := by
  induction xs with
  | nil => simp [recordCount]
  | cons hd xs ih =>
    obtain ⟨j,y⟩ := hd
    have eq (i : ι) : recordCount ((j,y)::xs) i = recordCount xs i + if i=j then 1 else 0 := by
      by_cases e : i=j
      · subst i; simp [recordCount]
      · simp [recordCount,e,Function.update_of_ne]
    simp only [eq,Finset.sum_add_distrib,ih]; simp

private theorem length_record (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι)
    (t : ℕ) (x : Past) : (gaussianRecord P A ch t x).length=t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [gaussianRecord,ih]

def mixtureLaw (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι) (h : ℝ) (T : ℕ) :=
  (reference P A T).withDensity (fun z => ENNReal.ofReal (product P A ch h T z))

/-- The second argument of the divergence is the distribution obtained by drawing independent
shifts and recording the stopped history of the learner on the corresponding shifted board. -/
theorem mixtureLaw_test (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι)
    {h : ℝ} (hh : 0<h) (T : ℕ) (f : Record T→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z,f z ∂mixtureLaw P A ch h T) =
    ∫⁻ θ,∫⁻ z,f z ∂reference P (shiftedBoard A ch θ) T ∂Measure.pi fun _ : ι => gaussianShiftPrior h := by
  rw [product_test P A ch T hh f mf]
  unfold mixtureLaw
  exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp
    (Finset.measurable_prod _ fun i _ => channel_m P A ch T hh i)) mf

private theorem loss_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X→ℝ) (hi : Integrable f μ) (mass : (∫ z,f z ∂μ)=1)
    (logI : Integrable (fun z => log (f z)) μ) :
    (∫ z,likelihoodLoss (f z) ∂μ)= -(∫ z,log (f z) ∂μ) := by
  unfold likelihoodLoss
  have mf : Integrable (fun z => f z-1) μ := hi.sub (integrable_const (1:ℝ))
  rw [integral_sub mf logI,integral_sub hi (integrable_const (1:ℝ)),mass]
  simp

/-- Capping at a deterministic time includes both all earlier first stops and the final
censored records. The right side uses the actual expected number of observed entries. -/
theorem stopped_gaussian_entropy (P : Rule n m) (A : Fin n→Fin m→ℝ) (ch : Cell n m→ι)
    {h : ℝ} (hh : 0<h) (T : ℕ) :
    let μ := reference P A T
    let ν := mixtureLaw P A ch h T
    InformationTheory.klDiv μ ν = ENNReal.ofReal (∑ i,∫ z,likelihoodLoss (channel P A ch h T i z) ∂μ) ∧
    InformationTheory.klDiv μ ν ≤ ENNReal.ofReal ((7/(2*h)) * ∫ z : Record T,(z.1.val:ℝ) ∂μ) := by
  classical
  let μ := reference P A T
  let M := channel P A ch h T
  let tot := product P A ch h T
  let k := (Fintype.card ι:ℝ)
  let τ := fun z : Record T => (z.1.val:ℝ)
  have mt : Measurable τ := (measurable_of_countable (f:=fun j : Fin (T+1) => (j.val:ℝ))).comp measurable_fst
  have it : Integrable τ μ := integrable_of_le_of_le mt.aestronglyMeasurable
    (g₁:=fun _ => (0:ℝ)) (g₂:=fun _ => (T:ℝ))
    (ae_of_all μ fun z => Nat.cast_nonneg z.1.val)
    (ae_of_all μ fun z => Nat.cast_le.mpr (Nat.le_of_lt_succ z.1.isLt))
    (integrable_const _) (integrable_const _)
  have mm i := channel_m P A ch T hh i
  have fp (i : ι) (z : Record T) : 0<M i z := spikeSlab_pos _ hh _ _
  have each i := integrals_of_evidence (μ:=μ) (M i) (mm i) (1/2) (by norm_num)
    (fun _ => evidence_half hh _ _) (channel_one P A ch T hh i)
  have tm : Measurable tot := Finset.measurable_prod _ fun i _ => mm i
  have lb (z : Record T) : (1/2:ℝ)^(Fintype.card ι)≤tot z := by
    simpa only [Finset.prod_const,Finset.card_univ] using Finset.prod_le_prod (s:=Finset.univ)
      (f:=fun _ : ι => (1/2:ℝ)) (g:=fun i => M i z) (fun _ _ => by norm_num) (fun _ _ => evidence_half hh _ _)
  have one := product_one P A ch T hh
  have full := integrals_of_evidence (μ:=μ) tot tm _ (by positivity) lb one
  have kl := klDiv_withDensity_eq_loss (μ:=μ) tot tm _ (by positivity) lb one
  have ltM (z : Record T) : log (tot z)=∑ i,log (M i z) := Real.log_prod _ _ fun i _ => (fp i z).ne'
  have total (z : Record T) : (∑ i,(recordCount (gaussianRecord P A ch z.1 z.2) i:ℝ)) = τ z := by
    rw [←Nat.cast_sum,sum_counts,length_record]
  have nneg (z : Record T) : 0≤4*h*log (tot z)+14*τ z+k*h := by
    let xs := gaussianRecord P A ch z.1 z.2
    have c (i : ι) : 0≤4*h*log (M i z)+14*(recordCount xs i:ℝ)+h :=
      (stoppedEvidenceCharge_nonneg h hh.le _ _).trans (charge_le_spikeSlab h hh _ _)
    have s := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => c i)
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      xs,total,←ltM,k] using s
  have stats (ω : Tape n m) : stoppedSampleCount P A ch T (atStage P ω T)=(observed P T ω).1.val := by
    unfold stoppedSampleCount
    simp_rw [stopped_stats P A ch _ T ω]
    exact (sum_counts _).trans (length_record ..)
  have recorded (ω : Tape n m) : stoppedRecordEvidence P A ch h T (atStage P ω T) = tot (observed P T ω) := by
    unfold stoppedRecordEvidence
    simp_rw [stopped_stats P A ch _ T ω]; rfl
  have lg := Real.measurable_log.comp tm
  have mg : Measurable (fun z => ENNReal.ofReal (4*h*log (tot z)+14*τ z+k*h)) :=
    ENNReal.measurable_ofReal.comp (((lg.const_mul _).add (mt.const_mul _)).add_const _)
  have bound : ENNReal.ofReal (k*h) ≤ ∫⁻ z,ENNReal.ofReal (4*h*log (tot z)+14*τ z+k*h) ∂μ := by
    unfold μ reference
    rw [lintegral_map mg (observed_m P T)]
    simpa only [recorded,stats,τ,k] using taped_stopped_logEvidence P A ch h hh T
  have integr := ((full.2.2.const_mul (4*h)).add (it.const_mul 14)).add (integrable_const (k*h))
  have convertIntegral := ofReal_integral_eq_lintegral_ofReal integr (ae_of_all μ nneg)
  simp only [Pi.add_apply] at convertIntegral
  rw [←convertIntegral] at bound
  have v := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg nneg)).mp bound
  have ii : Integrable (fun z => 4*h*log (tot z)+14*τ z) μ := (full.2.2.const_mul _).add (it.const_mul _)
  rw [integral_add ii (integrable_const _),
      integral_add (full.2.2.const_mul _) (it.const_mul _),integral_const_mul,integral_const_mul] at v
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at v
  change InformationTheory.klDiv μ (μ.withDensity (fun z => ENNReal.ofReal (tot z)))=
      ENNReal.ofReal (∑ i,∫ z,likelihoodLoss (M i z) ∂μ) ∧
    InformationTheory.klDiv μ (μ.withDensity (fun z => ENNReal.ofReal (tot z)))≤
      ENNReal.ofReal ((7/(2*h))*∫ z,τ z ∂μ)
  rw [kl,loss_integral tot full.1 full.2.1 full.2.2]
  constructor
  · apply congrArg ENNReal.ofReal
    simp_rw [fun i => loss_integral (M i) (each i).1 (each i).2.1 (each i).2.2,ltM]
    rw [integral_finset_sum _ (fun i _ => (each i).2.2),Finset.sum_neg_distrib]
  · apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.StoppedRecord
