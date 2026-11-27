import MatrixGames.AtomicValueCLT

/-! The first coordinate is measured on the perturbed game. The second
coordinate may be measured on the original board on the same probability space. -/
namespace GameUniqueness.TriangularJoint
open MeasureTheory ProbabilityTheory Real Filter Set ActualSupport ActualDeletion
  PoissonBridge JointGameLimit ValueFromShape BoundedSmoothing
open scoped Topology ENNReal NNReal

private theorem value_tight (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0 < ∫ x : ℝ, x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (δ : ℝ) (hδ : 0<δ) :
    ∃ R>0, ∀ᶠ n : ℕ in atTop, (law (smooth μ (A.amplitude (n+1))) (n+1) (n+1)).real
        {z | R < |ScoreInversion.scaledValue z|} < δ := by
  let ν := gaussianReal 0 ⟨π^2*(∫ x : ℝ, x^2 ∂μ)/4,by positivity⟩
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atBot (μ:=ν)).eventually_lt_const (show 0<δ/4 by positivity)).exists
  obtain ⟨t,ht⟩ := ((tendsto_cdf_atTop (μ:=ν)).eventually_const_lt (show 1-δ/4<1 by linarith)).exists
  rw [cdf_eq_real] at hb ht
  let R := |b|+|t|+1
  refine ⟨R,by dsimp [R]; positivity,?_⟩
  have low := (AtomicValueCLT.smooth_cdf_for A μ sym h₂ hv geom b).eventually_lt_const (show ν.real (Iic b)<δ/2 by linarith)
  have hi := (AtomicValueCLT.smooth_cdf_for A μ sym h₂ hv geom t).eventually_const_lt (show 1-δ/2<ν.real (Iic t) by linarith)
  filter_upwards [low,hi] with n l u
  let N := n+1
  let P := law (smooth μ (A.amplitude N)) N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  let f := @ScoreInversion.scaledValue N
  have mf : Measurable f := measurable_const.mul (Selector.measurable_v.comp (by unfold readBoard; fun_prop))
  have inc : {z | R < |f z|} ⊆ {z | f z≤b} ∪ {z | f z≤t}ᶜ := by
    intro z hz
    change R < |f z| at hz
    rcases lt_abs.mp hz with h|h
    · right; change ¬f z≤t; dsimp [R] at h; linarith [le_abs_self t,abs_nonneg b]
    · left; change f z ≤ b; dsimp [R] at h; linarith [neg_abs_le b,abs_nonneg t]
  have bound := (measureReal_mono (μ:=P) inc).trans (measureReal_union_le _ _)
  rw [measureReal_compl (measurableSet_le mf measurable_const),measureReal_univ_eq_one] at bound
  change P.real {z | f z≤b} < δ/2 at l
  change 1-δ/2 < P.real {z | f z≤t} at u
  exact bound.trans_lt (by linarith)

theorem approximate_in_probability (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : ∫ x : ℝ, x^2 ∂μ = σ^2)
    (geom : FeasibleShape.exclusion μ)
    (ε δ : ℝ) (he : 0<ε) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, let N := n+1; let ν := smooth μ (A.amplitude N)
      (law ν N N).real {z | ε < dist (decode (scoreMap ν N z)) (pairStat N σ z)} ≤ δ := by
  have hv : 0 < ∫ x : ℝ, x^2 ∂μ := var.symm ▸ sq_pos_of_pos hσ
  obtain ⟨R,hr,tr⟩ := value_tight A μ sym h₂ hv geom (δ/2) (half_pos hδ)
  let c := (2+π)*sqrt 2
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨η,hη,good⟩ := BoundedSmoothing.compact_pass_for A μ sym h₂ hv R (ε/c) (div_pos he hc)
  have bad := (SmoothedValueShape.triangular_shape_for A μ sym h₂ hv geom η hη).eventually_lt_const (half_pos hδ)
  filter_upwards [tr,bad,good] with n ht hb ok
  let N := n+1
  let ν := smooth μ (A.amplitude N)
  let P := law ν N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  let Y := @ScoreInversion.scaledValue N
  let E := {z : Flat N N | ¬(Close (Selector.q (readBoard z)) η ∧ Close (Selector.p (readBoard z)) η)}
  have inc : {z | ε < dist (decode (scoreMap ν N z)) (pairStat N σ z)} ⊆
      {z | R < |Y z|} ∪ E := by
    intro z h
    by_contra hnot
    have sm : |Y z|≤R := le_of_not_gt (fun h => hnot (Or.inl h))
    have both : Close (Selector.q (readBoard z)) η ∧ Close (Selector.p (readBoard z)) η :=
      Classical.byContradiction fun h => hnot (Or.inr h)
    have opt := Selector.optimal (readBoard z)
    have q := ok _ opt.2.1 both.1 (Y z) (abs_le.mp sm)
    have p := ok _ opt.1.1 both.2 (-(Y z)) (abs_le.mp (by rwa [abs_neg]))
    have vv : (⟨_,hv.le⟩ : ℝ≥0) = ⟨σ^2,sq_nonneg _⟩ := NNReal.eq var
    rw [vv] at q p
    have exactBd := JointGameLimit.approximate (symmetric μ sym (A.amplitude N)) (Nat.succ_pos n) z σ hσ (ε/c) ⟨q.le,p.le⟩
    change ε < _ at h
    apply not_lt_of_ge (exactBd.trans_eq ?_) h
    change c*(ε/c)=ε
    field_simp
  exact ((measureReal_mono (μ:=P) inc).trans (measureReal_union_le _ _)).trans
    ((add_le_add ht.le hb.le).trans_eq (by ring))

theorem smooth_joint (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : ∫ x : ℝ, x^2 ∂μ = σ^2)
    (geom : FeasibleShape.exclusion μ) :
    Tendsto (fun n : ℕ => pairLaw (smooth μ (A.amplitude (n+1))) (n+1) σ) atTop (𝓝 target) := by
  let ν (n : ℕ) := smooth μ (A.amplitude (n+1))
  letI : ∀ n, IsProbabilityMeasure (ν n) := fun n => inferInstanceAs (IsProbabilityMeasure (smooth μ _))
  letI : ∀ n, NoAtoms (ν n) := fun n => noAtoms μ (A.pos (Nat.succ_pos n)).ne'
  let Q : ProbabilityMeasure (ℝ×ℝ) := ⟨gaussianPair (1/4),inferInstance⟩
  let L := fun n : ℕ => (boardScoreLaw (ν n) (n+1)).map continuous_decode.measurable.aemeasurable
  have base := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (fun n : ℕ => boardScoreLaw (ν n) (n+1)) Q
    (triangular_fixed_clt ν (fun n => symmetric μ sym _)) continuous_decode
  have eqn : Q.map continuous_decode.measurable.aemeasurable = target := by
    apply Subtype.ext
    exact decode_gaussian
  rw [eqn] at base
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := ℝ×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp base).congr_dist ?_)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [approximate_in_probability A μ sym h₂ σ hσ var geom (ε/2) (ε/2) (half_pos he) (half_pos he)] with n h
  let N := n+1
  let P := law (ν n) N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  have pm : MeasurePreserving (scoreMap (ν n) N) P (boardScoreLaw (ν n) N).toMeasure := ⟨scoreMap_meas _ _,rfl⟩
  have m : MeasurePreserving decode (boardScoreLaw (ν n) N).toMeasure (L n).toMeasure := ⟨continuous_decode.measurable,rfl⟩
  have q : MeasurePreserving (pairStat N σ) P (pairLaw (ν n) N σ).toMeasure := ⟨pairStat_measurable ..,rfl⟩
  have bd := levy_coupling P (m.comp pm) q (ε/2) (ε/2) (half_pos he).le (half_pos he).le h
  rw [max_self] at bd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact bd.trans_lt (half_lt_self he)

abbrev Space (N : ℕ) := Fin N × Fin N → ℝ×ℝ

noncomputable def coupledStat (A : Schedule) (N : ℕ) (σ : ℝ) (z : Space N) : ℝ×ℝ :=
  (normalizedSupport (perturbed (A.amplitude N) z), ScoreInversion.scaledValue (original z)/σ)

theorem coupledStat_meas (A : Schedule) (N : ℕ) (σ : ℝ) : Measurable (coupledStat A N σ) := by
  have p : Measurable (perturbed (I := Fin N × Fin N) (A.amplitude N)) :=
    measurable_pi_lambda _ fun ij => (cell_meas _).comp (measurable_pi_apply ij)
  have o : Measurable (@original (Fin N × Fin N)) :=
    measurable_pi_lambda _ fun ij => measurable_fst.comp (measurable_pi_apply ij)
  exact ((pairStat_measurable N σ).fst.comp p).prodMk ((pairStat_measurable N σ).snd.comp o)

noncomputable def coupledLaw (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (σ : ℝ) :
    ProbabilityMeasure (ℝ×ℝ) := by
  let P := source μ (Fin N × Fin N)
  haveI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  exact ⟨P.map (coupledStat A N σ),isProbabilityMeasure_map (coupledStat_meas A N σ).aemeasurable⟩

theorem coupled_joint (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : ∫ x : ℝ,x^2 ∂μ=σ^2) (geom : FeasibleShape.exclusion μ) :
    Tendsto (fun n : ℕ => coupledLaw A μ (n+1) σ) atTop (𝓝 target) := by
  have base := smooth_joint A μ sym h₂ σ hσ var geom
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := ℝ×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp base).congr_dist ?_)
  have sm := A.small.div_const σ
  rw [zero_div] at sm
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [sm.eventually_lt_const he] with n small
  let N := n+1
  let ν := smooth μ (A.amplitude N)
  let P := source μ (Fin N × Fin N)
  let f := pairStat N σ ∘ perturbed (A.amplitude N)
  let g := coupledStat A N σ
  let d := (N:ℝ)*A.amplitude N/σ
  have ap := A.pos (Nat.succ_pos n)
  have dh : 0≤d := div_nonneg (mul_nonneg (Nat.cast_nonneg _) ap.le) hσ.le
  haveI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  have m : MeasurePreserving f P (pairLaw ν N σ).toMeasure :=
    (show MeasurePreserving (pairStat N σ) (law ν N N) (pairLaw ν N σ).toMeasure from
      ⟨pairStat_measurable ..,rfl⟩).comp (perturbed_pres μ _ _)
  have q : MeasurePreserving g P (coupledLaw A μ N σ).toMeasure := ⟨coupledStat_meas ..,rfl⟩
  have err (z : Space N) : dist (f z) (g z)≤d := by
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨(dist_self _).trans_le dh,?_⟩
    change |ScoreInversion.scaledValue (perturbed (A.amplitude N) z)/σ-ScoreInversion.scaledValue (original z)/σ|≤d
    rw [←sub_div,abs_div,abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (value_error (Nat.succ_pos n) ap.le z) hσ.le
  have bd := levy_coupling P m q d d dh dh (by
    rw [show {z | d < dist (f z) (g z)}=∅ from eq_empty_iff_forall_not_mem.mpr (fun z => not_lt_of_ge (err z))]
    simpa using dh)
  rw [max_self] at bd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact bd.trans_lt small

end GameUniqueness.TriangularJoint
