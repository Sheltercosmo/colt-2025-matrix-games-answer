import MatrixGames.ExponentialStrategyUniqueness
import MatrixGames.RowDeletedPointCertificates
import MatrixGames.ZeroValueBasis
import MatrixGames.SingularityFromTieDecay

/-! Exponential rarity of an exactly zero game value and square singularity,
for every fixed symmetric nondegenerate iid law with finite variance. -/
namespace GameUniqueness.ZeroValueDecay
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport
  VertexLatticeBounds DeletedCandidatePool
open scoped Topology BigOperators ENNReal

theorem ties (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) :
    ∃ c>0, ∃ C>0, ∀ (N : ℕ) (hN : 0<N), (iidColumns μ N).real {A | boardValue hN A=0}≤C*exp (-c*N) := by
  let σ := sqrt (∫ x : ℝ,x^2 ∂μ)
  have hσ : 0<σ := sqrt_pos.mpr hv
  have var : (∫ x : ℝ,x^2 ∂μ)=σ^2 := (sq_sqrt hv.le).symm
  have geom := FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var
  have fixed := UnconditionalAtomicLimits.fixed_surplus μ sym h₂ σ hσ var
  have prof := UnconditionalAtomicLimits.profile_of_second μ sym h₂
  obtain ⟨e,he,A,hA,a,ha,points⟩ := vertices μ sym h₂ hv geom prof (1/4) (by norm_num)
  obtain ⟨ε,hε,η,hη,δ,hδ,lists⟩ := exists_pool (e/2) (half_pos he)
  obtain ⟨D,b,B,r,hb,C,hC,c,hc,R⟩ := ReadyGeometry.ready_boards μ sym h₂ hv geom fixed ε η δ hε hη hδ
  let f := min a (min c (e/4))
  have hf : 0<f := lt_min ha (lt_min hc (by positivity))
  let K := C+A+4/e
  have hK : 0<K := by dsimp [K]; positivity
  have eventual : ∀ᶠ n : ℕ in atTop, let N := n+1
      (iidColumns μ N).real {A | boardValue (Nat.succ_pos n) A=0}≤K*exp (-f*N) := by
    filter_upwards [R,points] with n readyN pointN
    let N := n+1
    obtain ⟨one,small,smallD,pr⟩ := readyN
    obtain ⟨pool,meas,cap,loc⟩ := lists n (r n) D b B hb one small smallD
    let W : Set (Flat N N) := {z | ready (r n) D b ε η B z ∧ ∀ v p q,
      RowOptimalAt (readBoard z) v p → IsVertex (ColOptimalAt (readBoard z) v) q →
        (1/4:ℝ)*N≤((support q).card:ℝ)}
    let E := {A | boardValue (Nat.succ_pos n) A=0}
    let swap := fun A : Fin N → Fin N → ℝ => fun i j => A j i
    have fin := DeletedPointCertificates.finite μ n e he (swap ⁻¹' E) W pool meas cap (by
      intro A zero good
      obtain ⟨p,q,hp,hq⟩ := boardValue_spec (Nat.succ_pos n) (swap A)
      change boardValue (Nat.succ_pos n) (swap A)=0 at zero
      rw [zero] at hp hq
      change RowOptimalAt A 0 p at hp
      change ColOptimalAt A 0 q at hq
      obtain ⟨t,vertex,_,_⟩ := TightFace.col_vertex_of_face hq
      obtain ⟨I,active,sz,i,mem,eq⟩ := ZeroValueBasis.recover hp vertex
      exact ⟨0,p,t,hp,vertex,good.2 _ _ _ hp vertex,i,(I,support t),
        loc A good.1 0 p t hp vertex I active sz i,eq,(Finset.mem_filter.mp (active mem)).2⟩)
    have mp : (iidColumns μ N).real (swap ⁻¹' E)=(iidColumns μ N).real E :=
      congrArg ENNReal.toReal ((iidColumns_transpose μ N).measure_preimage
        (measurableSet_eq_fun (measurable_boardValue _) measurable_const).nullMeasurableSet)
    have decay (t : ℝ) (ht : f≤t) : exp (-t*N)≤exp (-f*N) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg N))
    have p := pointN.trans (mul_le_mul_of_nonneg_left (decay a (min_le_left ..)) hA.le)
    have q := pr.trans (mul_le_mul_of_nonneg_left (decay c ((min_le_right ..).trans (min_le_left ..))) hC.le)
    have s := mul_le_mul_of_nonneg_left (decay (e/4) ((min_le_right ..).trans (min_le_right ..))) (show 0≤4/e by positivity)
    exact ((mp.symm.le.trans fin).trans (add_le_add (add_le_add q p) s)).trans_eq (by dsimp only [K]; ring)
  obtain ⟨m,H⟩ := eventually_atTop.mp eventual
  refine ⟨f,hf,K+exp (f*(m+1:ℕ)),by positivity,?_⟩
  intro N pos
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_cases hlarge : m≤n
  · exact (H n hlarge).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)
  letI : IsProbabilityMeasure (iidColumns μ (n+1)) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  apply (measureReal_le_one (μ:=iidColumns μ (n+1))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (exp_pos _).le)
  rw [←exp_add,one_le_exp_iff]
  have ne : ((n+1:ℕ):ℝ)≤(m+1:ℕ) := by exact_mod_cast (show n+1≤m+1 by omega)
  linarith only [mul_le_mul_of_nonneg_left ne hf.le]

theorem singularity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) :
    ∃ c>0, ∃ C>0, ∀ N : ℕ, (iidColumns μ N).real (TieRates.singular N)≤C*exp (-c*N) :=
  (ReverseTieRank.exponential_ties_iff_singularity μ sym (RectangularDefect.ne_dirac_zero_of_second_pos μ hv)).mp
    (ties μ sym h₂ hv)

end GameUniqueness.ZeroValueDecay
