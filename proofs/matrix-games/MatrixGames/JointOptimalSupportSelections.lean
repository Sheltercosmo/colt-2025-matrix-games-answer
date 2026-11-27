import MatrixGames.GameFluctuations

/-! Transfer the fluctuation theorem from the canonical support to any two
measurable attained support sizes on the same board, including both players. -/
namespace GameUniqueness.BothSupportFluctuations
open MeasureTheory ProbabilityTheory Set Filter Real ActualSupport ActualDeletion JointGameLimit SupportRange
open scoped ENNReal Topology

structure Selection (n : ℕ) where
  size : Flat (n+1) (n+1) → ℕ
  measurable : Measurable size
  attained : ∀ z, occurs z (size z)

noncomputable def center (N k : ℕ) := ((k:ℝ)-N/2)/sqrt ((N:ℝ)/8)
def duplicate (p : ℝ×ℝ) : ℝ×ℝ×ℝ := (p.1,p.1,p.2)
theorem cont : Continuous duplicate := continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)

noncomputable def triple {n : ℕ} (x y : Selection n) (σ : ℝ) (z : Flat (n+1) (n+1)) : ℝ×ℝ×ℝ :=
  (center (n+1) (x.size z), center (n+1) (y.size z), ScoreInversion.scaledValue z/σ)

theorem hm {n : ℕ} (x y : Selection n) (σ : ℝ) : Measurable (triple x y σ) :=
  ((Measurable.of_discrete : Measurable (center (n+1))).comp x.measurable).prodMk
    (((Measurable.of_discrete : Measurable (center (n+1))).comp y.measurable).prodMk
      (measurable_snd.comp (pairStat_measurable (n+1) σ)))

noncomputable def tripleLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (x y : Selection n)
    (σ : ℝ) : ProbabilityMeasure (ℝ×ℝ×ℝ) :=
  ⟨(law μ (n+1) (n+1)).map (triple x y σ),isProbabilityMeasure_map (hm x y σ).aemeasurable⟩

noncomputable def tripleTarget : ProbabilityMeasure (ℝ×ℝ×ℝ) := target.map cont.measurable.aemeasurable

private theorem same_size {n : ℕ} (x : Selection n) (z : Flat (n+1) (n+1))
    (hz : z∉badSupportBoards (n+1)) : x.size z=Selector.K (readBoard z) := by
  have all := singleton_of_unique z (Classical.not_not.mp hz)
  have sel : occurs z (Selector.K (readBoard z)) :=
    ⟨_,_,_,(Selector.optimal (readBoard z)).1,(Selector.optimal (readBoard z)).2,Or.inl rfl⟩
  have hx := mem_interval (x.attained z)
  have hy := mem_interval sel
  exact le_antisymm ((hx.2.trans_eq all).trans hy.1) ((hy.2.trans_eq all).trans hx.1)

theorem joint_selections (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (AtomicBridge.atomMass μ).toReal<1)
    (σ : ℝ) (limits : GameFluctuations.Limits μ σ) (x y : (n : ℕ) → Selection n) :
    Tendsto (fun n : ℕ => tripleLaw μ (x n) (y n) σ) atTop (𝓝 tripleTarget) := by
  let T := fun n => (pairLaw μ (n+1) σ).map cont.measurable.aemeasurable
  have base : Tendsto T atTop (𝓝 tripleTarget) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ limits.joint cont
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := ℝ×ℝ×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp base).congr_dist ?_)
  obtain ⟨c,hc,C,hC,H⟩ := MixedGeneral.exponential_unique_equal_support μ sym hd
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have small : Tendsto (fun n : ℕ => C*exp (-c*(n+1:ℕ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hc)).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [small.eventually_lt_const he] with n hs
  let N := n+1
  let P := law μ N N
  let E := badSupportBoards N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  let f := duplicate ∘ pairStat N σ
  let g := triple (x n) (y n) σ
  have pm : MeasurePreserving (pairStat N σ) P (pairLaw μ N σ).toMeasure := ⟨pairStat_measurable ..,rfl⟩
  have pf : MeasurePreserving f P (T n).toMeasure := (show MeasurePreserving duplicate
    (pairLaw μ N σ).toMeasure (T n).toMeasure from ⟨cont.measurable,rfl⟩).comp pm
  have pg : MeasurePreserving g P (tripleLaw μ (x n) (y n) σ).toMeasure := ⟨hm ..,rfl⟩
  have dist : levyProkhorovDist (T n).toMeasure (tripleLaw μ (x n) (y n) σ).toMeasure ≤ P.real E := by
    apply levyProkhorovDist_le_of_forall_le _ _ measureReal_nonneg
    intro t U pos hu
    rw [←pf.measure_preimage hu.nullMeasurableSet,←pg.measure_preimage Metric.isOpen_thickening.measurableSet.nullMeasurableSet]
    have inc : f ⁻¹' U ⊆ g ⁻¹' Metric.thickening t U ∪ E := by
      intro z hz
      by_cases bad : z∈E
      · exact Or.inr bad
      have hsame : g z=f z := by
        dsimp only [g,f,triple,Function.comp_def,duplicate,pairStat]
        rw [same_size _ z bad,same_size _ z bad]
        rfl
      apply Or.inl
      rw [Set.mem_preimage,hsame]
      exact Metric.self_subset_thickening (measureReal_nonneg.trans_lt pos) _ hz
    have cost : P E ≤ ENNReal.ofReal t := by
      rw [←ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal pos.le
    exact (measure_mono inc).trans ((measure_union_le _ _).trans (add_le_add_left cost _))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (dist.trans (H N (Nat.succ_pos n))).trans_lt hs

end GameUniqueness.BothSupportFluctuations
