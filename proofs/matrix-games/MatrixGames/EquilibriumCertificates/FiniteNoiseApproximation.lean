import MatrixGames.EquilibriumCertificates.ConditionalNoiseTransport
import MatrixGames.EquilibriumCertificates.EncodingNoiseAtoms

/-! # Coupling a real observation to a screened rational law

A bounded, centered approximation of the input is partitioned in space.
Conditional means retain the variance bound. Rounding their weights and
encoding the resulting locations gives an accepted finite table. The
coupling is constructed on the original observation, so the conclusion
also covers input laws with atoms at bin boundaries.
-/
namespace GameUniqueness.EquilibriumCertificates.NoiseNet
open MeasureTheory ProbabilityTheory Finset Real BoundedNoiseBins FiniteNoisePartition
open ConditionalAtoms RationalWeights DiscreteNoiseTransport NoiseTables RationalNoiseScreen
open scoped BigOperators NNReal ENNReal
noncomputable section

abbrev Columns (B a : ℚ) := Option (Index B a)

def CoupledAt (μ ν : Measure ℝ) (budget : ℝ) : Prop :=
  ∃ P : Measure (ℝ×ℝ), IsProbabilityMeasure P ∧ P.map Prod.fst=μ ∧ P.map Prod.snd=ν ∧
    Integrable (fun z : ℝ×ℝ => |z.1-z.2|) P ∧ (∫ z : ℝ×ℝ,|z.1-z.2| ∂P)≤budget

theorem bounded_signal_approximation {μ : Measure ℝ} [IsProbabilityMeasure μ] (ii : Integrable id μ)
    (Y : ℝ→ℝ) (my : Measurable Y) (mean : ∫ w,Y w ∂μ=0)
    {B a η h : ℚ} (bp : 0≤B) (ap : 0<a) (ep : 0<η) (hp : 0<h)
    (bd : ∀ w,|Y w|≤(B:ℝ)) (sg : HasSubgaussianMGF Y (BlockContrast.sqNN (η:ℝ)) μ)
    {J : ℕ} (jp : 0<J) :
    ∃ d∈candidates (Columns B a) J B η h,
      CoupledAt μ (law (mass d) (output d η))
        ((∫ w,|w-Y w| ∂μ)+2*(a:ℝ)+2*(B:ℝ)*Fintype.card (Index B a)/J+
          ((h:ℝ)+2*((h:ℝ)/(η:ℝ))*(B:ℝ))) := by
  let k : ℝ→Index B a := key Y ap bd
  have mk : Measurable k := key_measurable my ap bd
  let ν := component μ k 0
  letI (i : Index B a) : IsProbabilityMeasure (ν i) := component_probability 0 i
  let w := weight μ k
  let p (i : Index B a) := (w i:ℝ)
  let v (i : Index B a) := ∫ x,Y x ∂ν i
  have nn (i) : 0≤p i := (w i).coe_nonneg
  have full : ∑ i,p i=1 := by
    change ∑ i,(weight μ k i:ℝ)=1
    rw [←NNReal.coe_sum,full_weight mk]; rfl
  let ref (i : Index B a) := (i:ℤ)*(a:ℝ)
  have close (x : ℝ) : |Y x-ref (k x)|≤a := edge_error Y ap bd x
  obtain ⟨bv,dev⟩ := center_error (μ:=μ) mk 0 my ref bd close
  obtain ⟨mv,mgf⟩ := barycentric_moments mk 0 my bd sg
  have zero : ∑ i,p i*v i=0 := mv.trans mean
  let q := column J p
  let u := site J p v
  obtain ⟨nq,fq⟩ := columns_probability jp nn full
  obtain ⟨mq,gq⟩ := column_moments jp nn full v
  have bR : 0≤(B:ℝ) := by exact_mod_cast bp
  have bu : ∀ j,|u j|≤(B:ℝ) := sites_bounded jp nn full bR bv
  letI : MeasurableSpace (Columns B a) := ⊤
  letI : DiscreteMeasurableSpace (Columns B a) := ⟨fun _ => trivial⟩
  obtain ⟨d,mem,m,loc⟩ := encode (I:=Columns B a) (J:=J) (counts nn full) q
    (counts_mass jp nn full) nq fq u (mq.trans zero) ep hp bu (fun t => (gq t).trans (mgf t))
  let r := table J p
  have rows (i : Index B a) : ∑ j,r i j=w i := NNReal.eq (row_total jp nn i)
  have rfull : (∑ i,∑ j,(r i j:ℝ))=1 := by
    simp only [←NNReal.coe_sum,rows]; rw [NNReal.coe_sum]; exact full
  let y (j : Columns B a) := (output d η j:ℝ)
  let P := coupling r ν y
  have pm := marginals r ν y
  have first : P.map Prod.fst=μ := by
    change (coupling r ν y).map Prod.fst=_
    rw [pm.1]; simp only [rows]; exact decompose mk 0
  have col (j : Columns B a) : ∑ i,r i j=Real.toNNReal (mass d j:ℝ) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by rw [m]; exact_mod_cast nq j),m]
    exact column_total jp nn full j
  have second : P.map Prod.snd=law (mass d) (output d η) := by
    change (coupling r ν y).map Prod.snd=_
    rw [pm.2]; simp only [col]; rfl
  have pr : IsProbabilityMeasure P := by
    constructor
    have e := congrArg (fun Q : Measure ℝ => Q Set.univ) first
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using e
  have yi : Integrable Y μ := (integrable_const (B:ℝ)).mono' my.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using bd x)
  refine ⟨d,mem,P,pr,first,second,integrable_cost r ν y (fun i j =>
    ((component_integrable (μ:=μ) (k:=k) 0 i ii measurable_id).sub (integrable_const (y j))).abs),?_⟩
  have part := partition_cost mk r rows Y v y ii my yi dev
  have dis := displaced_output r v u y rfull loc
  have base := table_displacement jp nn full bR bv
  change (∑ i,∑ j,(r i j:ℝ)*|v i-u j|)≤2*(B:ℝ)*Fintype.card (Index B a)/J at base
  linarith only [part,dis,base]

end
end GameUniqueness.EquilibriumCertificates.NoiseNet
