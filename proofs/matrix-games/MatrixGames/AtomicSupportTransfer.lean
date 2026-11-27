import MatrixGames.CoupledSupportValueLimit
import MatrixGames.PerturbedSupportEnvelope
import MatrixGames.JointOptimalSupportSelections
import MatrixGames.FiniteVarianceDirectionExclusion

/-! Transfer to support labels attained on the original board at the central-limit scale. -/
namespace GameUniqueness.AtomicSupportTransfer
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport Selector
  JointGameLimit BoundedSmoothing TriangularJoint PerturbedSupportEnvelope BothSupportFluctuations
open scoped ENNReal Topology

/-- The condition is on every original optimal strategy of both players at once.
The surplus is its number of tight constraints minus its positive support size. -/
def smallSurplus (μ : Measure ℝ) : Prop := ∀ θ : ℝ, 0<θ →
  Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real (good (n+1) ⌊θ*sqrt (n+1:ℕ)⌋₊)ᶜ)
    atTop (𝓝 0)

/-- The support is selected by the atomless perturbation, whereas the value
is calculated on the unperturbed iid board with the same original entries. -/
theorem perturbed_support_original_value (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) :
    Tendsto (fun n : ℕ => coupledLaw A μ (n+1) σ) atTop (𝓝 target) :=
  coupled_joint A μ sym h₂ σ hσ var (FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var)

private theorem dist_le {n : ℕ} (A : Schedule) (x y : Selection n) (σ ε : ℝ) (he : 0<ε)
    (z : Space (n+1)) (d : ℕ) (bd : (d:ℝ)≤ε/(8*sqrt 8)*sqrt (n+1:ℕ))
    (good : ¬discrepant d (original z) (perturbed (A.amplitude (n+1)) z)) :
    dist (duplicate (coupledStat A (n+1) σ z)) (triple x y σ (original z)) ≤ ε/4 := by
  let N := n+1
  let M := K (readBoard (perturbed (A.amplitude N) z))
  have γ : 0<sqrt (8:ℝ) := by positivity
  have pos : 0<(N:ℝ) := by exact_mod_cast Nat.succ_pos n
  have sup (v : Selection n) :
      dist (normalizedSupport (perturbed (A.amplitude N) z)) (center N (v.size (original z))) ≤ ε/4 := by
    have h : |(M:ℝ)-(v.size (original z):ℝ)|≤2*(d:ℝ) :=
      le_of_not_gt (fun large => good ⟨_,v.attained _,large⟩)
    rw [Real.dist_eq]
    change |((M:ℝ)-N/2)/sqrt ((N:ℝ)/8)-((v.size (original z):ℝ)-N/2)/sqrt ((N:ℝ)/8)|≤ε/4
    rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_nonneg (sqrt_nonneg _),
      div_le_iff₀ (sqrt_pos.mpr (by positivity)),sqrt_div pos.le]
    exact (h.trans (mul_le_mul_of_nonneg_left bd zero_le_two)).trans_eq (by
      change 2*(ε/(8*sqrt 8)*sqrt N)=_
      field_simp; ring)
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨sup x,?_⟩
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨sup y,(dist_self _).trans_le (by positivity)⟩

theorem selections_of_surplus (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (surplus : smallSurplus μ)
    (x y : (n : ℕ) → Selection n) :
    Tendsto (fun n : ℕ => tripleLaw μ (x n) (y n) σ) atTop (𝓝 tripleTarget) := by
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := ℝ×ℝ×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let θ := ε/(8*sqrt 8)
  let d (n : ℕ) := ⌊θ*sqrt (n+1:ℕ)⌋₊
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨A,bd⟩ := PerturbedSupportEnvelope.diagonal μ d
  let T (n : ℕ) := (coupledLaw A μ (n+1) σ).map cont.measurable.aemeasurable
  have cv : Tendsto T atTop (𝓝 tripleTarget) := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (perturbed_support_original_value A μ sym h₂ σ hσ var) cont
  have cv' := Metric.tendsto_nhds.mp (e.continuous.continuousAt.tendsto.comp cv) (ε/2) (half_pos he)
  have inv : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have cost := (surplus θ hθ).add inv
  rw [zero_add] at cost
  filter_upwards [cv',cost.eventually_le_const (by positivity : 0<ε/4)] with n close cheap
  let N := n+1
  let P := source μ (Fin N × Fin N)
  haveI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  let f := duplicate ∘ coupledStat A N σ
  let g := triple (x n) (y n) σ ∘ original
  have pf : MeasurePreserving f P (T n).toMeasure :=
    (show MeasurePreserving duplicate (coupledLaw A μ N σ).toMeasure (T n).toMeasure from ⟨cont.measurable,rfl⟩).comp
      (show MeasurePreserving (coupledStat A N σ) P (coupledLaw A μ N σ).toMeasure from ⟨coupledStat_meas ..,rfl⟩)
  have pg : MeasurePreserving g P (tripleLaw μ (x n) (y n) σ).toMeasure :=
    (show MeasurePreserving (triple (x n) (y n) σ) (law μ N N) _ from ⟨hm ..,rfl⟩).comp (original_pres μ _)
  have prob : P.real {z | ε/4<dist (f z) (g z)} ≤ ε/4 := by
    have inc : {z | ε/4<dist (f z) (g z)} ⊆ {z | discrepant (d n) (original z) (perturbed (A.amplitude N) z)} := by
      intro z hz
      by_contra no
      exact (not_lt_of_ge (dist_le A (x n) (y n) σ ε he z (d n)
        (Nat.floor_le (mul_nonneg hθ.le (sqrt_nonneg _))) no)) hz
    exact (measureReal_mono (μ:=P) inc).trans ((bd n).trans cheap)
  have gap := PoissonBridge.levy_coupling P pf pg (ε/4) (ε/4) (by positivity) (by positivity) prob
  rw [max_self] at gap
  change dist (e (tripleLaw μ (x n) (y n) σ)) (e tripleTarget)<ε
  apply (dist_triangle _ (e (T n)) _).trans_lt
  rw [dist_comm (e (tripleLaw μ (x n) (y n) σ))]
  change dist (e (T n)) (e tripleTarget)<ε/2 at close
  change dist (e (T n)) (e (tripleLaw μ (x n) (y n) σ))≤ε/4 at gap
  linarith only [gap,close,he]

private noncomputable def canonical (n : ℕ) : Selection n where
  size z := K (readBoard z)
  measurable := measurable_K.comp (by unfold readBoard; fun_prop)
  attained z := ⟨_,_,_,(optimal (readBoard z)).1,(optimal (readBoard z)).2,Or.inl rfl⟩

theorem actual_joint_of_surplus (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (surplus : smallSurplus μ) :
    Tendsto (fun n : ℕ => pairLaw μ (n+1) σ) atTop (𝓝 target) := by
  let f (u : ℝ×ℝ×ℝ) := (u.1,u.2.2)
  have fc : Continuous f := continuous_fst.prodMk continuous_snd.snd
  have base := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (selections_of_surplus μ sym h₂ σ hσ var surplus canonical canonical) fc
  have targ : tripleTarget.map fc.measurable.aemeasurable=target := by
    apply Subtype.ext
    change Measure.map f (Measure.map duplicate target.toMeasure)=target.toMeasure
    rw [Measure.map_map fc.measurable cont.measurable]
    exact Measure.map_id
  rw [targ] at base
  apply base.congr' (.of_forall fun n => ?_)
  apply Subtype.ext
  change Measure.map f (Measure.map (triple (canonical n) (canonical n) σ) (law μ (n+1) (n+1)))=_
  rw [Measure.map_map fc.measurable (hm ..)]
  rfl

end GameUniqueness.AtomicSupportTransfer
