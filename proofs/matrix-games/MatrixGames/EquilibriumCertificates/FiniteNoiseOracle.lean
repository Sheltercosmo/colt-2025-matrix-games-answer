import MatrixGames.EquilibriumCertificates.EffectiveSubgaussianNoiseNet
import MatrixGames.EquilibriumCertificates.LatticeFeedbackChannel
import MatrixGames.EquilibriumCertificates.FiniteTableStability
import MatrixGames.EquilibriumCertificates.AtomicObservationBins

/-! # Comparing a true cell oracle to a finite noise assignment

A centered rational law is chosen once for each cell and shifted by the
true mean. This is an admissible oracle at the same board. After uniform
smoothing and binning, the two symbol laws differ by at most ξ/(2r)
for bounded tests, in both directions, regardless of the cell mean.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set UniformSmoothing NoiseNet NoiseTables BlockContrast
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {n m : ℕ} {A : Fin n→Fin m→ℝ}

abbrev NetMember (η ξ : ℚ) := ↥(net η ξ)
def atomLaw {η ξ : ℚ} (d : NetMember η ξ) := RationalNoiseScreen.law (mass d.1) (output d.1 η)

private theorem translate_law {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (v : ℝ) (mean : ∫ x : ℝ,x ∂μ=0) (sg : HasSubgaussianMGF id c μ) :
    let ν := μ.map (fun x : ℝ => v+x)
    IsProbabilityMeasure ν ∧ (∫ x : ℝ,x ∂ν)=v ∧ HasSubgaussianMGF (fun x : ℝ => x-v) c ν := by
  have mv : Measurable (fun x : ℝ => v+x) := measurable_const.add measurable_id
  have ii : Integrable id μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0) (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 1
  refine ⟨isProbabilityMeasure_map mv.aemeasurable,?_,?_⟩
  · change (∫ x,id x ∂(μ.map (fun x : ℝ => v+x)))=v
    rw [integral_map mv.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x,v+x ∂μ)=v
    have ix : Integrable (fun x : ℝ => x) μ := ii
    rw [integral_add (integrable_const _) ix,mean]; simp
  · constructor
    · intro t
      have mt : Measurable (fun x : ℝ => Real.exp (t*(x-v))) := by fun_prop
      rw [integrable_map_measure mt.aestronglyMeasurable mv.aemeasurable]
      simpa [Function.comp_def] using sg.integrable_exp_mul t
    · intro t
      have mt : Measurable (fun x : ℝ => Real.exp (t*(x-v))) := by fun_prop
      rw [mgf_map (X:=fun x : ℝ => x-v) (t:=t) mv.aemeasurable mt.aestronglyMeasurable]
      simpa [mgf,Function.comp_def] using sg.mgf_le t

def netOracle (A : Fin n→Fin m→ℝ) {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ)
    (d : Cell n m→NetMember η ξ) : CellLaws A (sqNN (η:ℝ)) where
  marginal u := (atomLaw (d u)).map (fun x => A u.1 u.2+x)
  probability u := by
    letI : IsProbabilityMeasure (atomLaw (d u)) := ((effective_noise_net ep xp).1 _ (d u).2).1
    exact isProbabilityMeasure_map (show Measurable (fun x : ℝ => A u.1 u.2+x) by fun_prop).aemeasurable
  mean u := by
    obtain ⟨prob,mean,sg⟩ := (effective_noise_net ep xp).1 _ (d u).2
    letI := prob
    exact (translate_law (A u.1 u.2) mean sg).2.1
  proxy u := by
    obtain ⟨prob,mean,sg⟩ := (effective_noise_net ep xp).1 _ (d u).2
    letI := prob
    exact (translate_law (A u.1 u.2) mean sg).2.2

theorem smoothed_source {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω→ℝ}
    (mp : MeasurePreserving X P μ) {r : ℝ} (rp : 0<r) :
    smoothedLaw P X r=smoothedLaw μ id r := by
  letI := jitter_probability rp
  have pair := mp.prod (MeasurePreserving.id (jitter r))
  rw [smoothedLaw,smoothedLaw,←pair.map_eq]
  change _ = Measure.map (fun z : ℝ×ℝ => z.1+z.2) ((P.prod (jitter r)).map (Prod.map X id))
  rw [Measure.map_map (show Measurable (fun z : ℝ×ℝ => z.1+z.2) by fun_prop) pair.measurable]
  rfl

theorem cell_fit {μ : Measure ℝ} [IsProbabilityMeasure μ] {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ)
    {v : ℝ} (mean : ∫ x : ℝ,x ∂μ=v) (sg : HasSubgaussianMGF (fun x : ℝ => x-v) (sqNN (η:ℝ)) μ) :
    ∃ d : NetMember η ξ, ∀ r : ℝ, 0<r →
      let Q := (atomLaw d).map (fun x => v+x)
      TestBound (smoothedLaw μ id r) (smoothedLaw Q id r) (ENNReal.ofReal ((ξ:ℝ)/(2*r))) ∧
      TestBound (smoothedLaw Q id r) (smoothedLaw μ id r) (ENNReal.ofReal ((ξ:ℝ)/(2*r))) := by
  let M := μ.map (fun x : ℝ => x-v)
  have mm : Measurable (fun x : ℝ => x-v) := measurable_id.sub_const _
  have shift : Measurable (fun x : ℝ => v+x) := measurable_const.add measurable_id
  letI : IsProbabilityMeasure M := isProbabilityMeasure_map mm.aemeasurable
  have centered : ∫ x : ℝ,x ∂M=0 := by
    have ii : Integrable id μ := ((centered_first sg).add (integrable_const v)).congr (ae_of_all _ fun x => by simp)
    change (∫ x,id x ∂(μ.map (fun x : ℝ => x-v)))=0
    rw [integral_map mm.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x,x-v ∂μ)=0
    have ix : Integrable (fun x : ℝ => x) μ := ii
    rw [integral_sub ix (integrable_const _),mean]; simp
  obtain ⟨d,hd,P,pr,fst,snd,dist,cost⟩ := (effective_noise_net ep xp).2 M inferInstance centered (centered_law sg)
  let dl : NetMember η ξ := ⟨d,hd⟩
  letI := pr
  letI : IsProbabilityMeasure (atomLaw dl) := ((effective_noise_net ep xp).1 d hd).1
  let Q := (atomLaw dl).map (fun x => v+x)
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map shift.aemeasurable
  have left : MeasurePreserving (fun z : ℝ×ℝ => v+z.1) P μ := by
    refine ⟨shift.comp measurable_fst,?_⟩
    change P.map ((fun x : ℝ => v+x) ∘ Prod.fst)=μ
    rw [←Measure.map_map shift measurable_fst,fst]
    dsimp only [M]; rw [Measure.map_map shift mm]
    simp [Function.comp_def]
  have right : MeasurePreserving (fun z : ℝ×ℝ => v+z.2) P Q := by
    refine ⟨shift.comp measurable_snd,?_⟩
    change P.map ((fun x : ℝ => v+x) ∘ Prod.snd)=Q
    rw [←Measure.map_map shift measurable_snd,snd]; rfl
  refine ⟨dl,fun r rp => ?_⟩
  change TestBound (smoothedLaw μ id r) (smoothedLaw Q id r) _ ∧ TestBound (smoothedLaw Q id r) (smoothedLaw μ id r) _
  rw [←smoothed_source left rp,←smoothed_source right rp]
  constructor
  · apply smoothed_test_bound left.measurable right.measurable _ rp _
    · simpa only [add_sub_add_left_eq_sub] using dist
    · simpa only [add_sub_add_left_eq_sub] using cost
  · apply smoothed_test_bound right.measurable left.measurable _ rp _
    · simpa only [add_sub_add_left_eq_sub,abs_sub_comm _ (Prod.fst _)] using dist
    · simpa only [add_sub_add_left_eq_sub,abs_sub_comm _ (Prod.fst _)] using cost

theorem binned_net_assignment {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (E : CellLaws A (sqNN (η:ℝ))) :
    ∃ d : Cell n m→NetMember η ξ, ∀ (W : Finset ℤ) (o : Cell n m→ℝ) (h r : ℝ) (rp : 0<r) (a : Cell n m),
      let enc := gridEncoder W o h r rp
      let F := netOracle A ep xp d
      TestBound (symbolLaw enc E a) (symbolLaw enc F a) (ENNReal.ofReal ((ξ:ℝ)/(2*r))) ∧
      TestBound (symbolLaw enc F a) (symbolLaw enc E a) (ENNReal.ofReal ((ξ:ℝ)/(2*r))) := by
  have cell (a : Cell n m) := @cell_fit (E.marginal a) (E.probability a) η ξ ep xp (A a.1 a.2) (E.mean a) (E.proxy a)
  choose d hd using cell
  refine ⟨d,fun W o h r rp a => ?_⟩
  let F := netOracle A ep xp d
  change TestBound (symbolLaw (gridEncoder W o h r rp) E a) (symbolLaw (gridEncoder W o h r rp) F a) _ ∧ TestBound (symbolLaw (gridEncoder W o h r rp) F a) (symbolLaw (gridEncoder W o h r rp) E a) _
  rw [←(gridEncoder_law W o h r rp E a).map_eq,←(gridEncoder_law W o h r rp F a).map_eq]
  exact ⟨push_test (hd a r rp).1 (windowBin_m ..),push_test (hd a r rp).2 (windowBin_m ..)⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
