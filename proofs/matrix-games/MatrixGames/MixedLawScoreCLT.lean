import MatrixGames.GaussianPerturbationCoupling
import MatrixGames.TriangularFixedBoardScoreCLT
import MatrixGames.MixedLawExponentialUniqueness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Transfer fixed-board score universality through a positive diffuse component. -/
namespace GameUniqueness.PoissonBridge
open Set Filter MeasureTheory ProbabilityTheory Selector ActualSupport ActualDeletion Metric
open scoped BigOperators Topology ENNReal NNReal

noncomputable def scoreMap (μ : Measure ℝ) (N : ℕ) (b : Flat N N) :=
  stateScores N (boardState μ b)
theorem scoreMap_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    Measurable (scoreMap μ N) := (measurable_stateScores _).comp (measurable_boardState _ _)

theorem coordinate_distance {N k : ℕ} (hN : 0<N) (f g : ℝ≥0) :
    |ambientScore N k f-ambientScore N k g| = Real.sqrt N*|(f:ℝ)-(g:ℝ)| := by
  have sn : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have eq : ambientScore N k f-ambientScore N k g = Real.sqrt N*((f:ℝ)-(g:ℝ)) := by
    unfold ambientScore
    rw [←sub_div]
    apply (div_eq_iff sn.ne').mpr
    rw [mul_right_comm,←sq,Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  rw [eq,abs_mul,abs_of_pos sn]

private theorem jump_small (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} {N k : ℕ}
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (hk : a*N ≤ (k:ℝ)) :
    (AtomicBridge.atomMass μ).toReal^k ≤ Real.exp (-(a*(1-(AtomicBridge.atomMass μ).toReal))*N) := by
  let d := (AtomicBridge.atomMass μ).toReal
  have p := pow_le_pow_left₀ (n := k) ENNReal.toReal_nonneg
    (show d ≤ Real.exp (-(1-d)) by linarith [Real.add_one_le_exp (-(1-d))])
  rw [←Real.exp_nat_mul] at p
  apply p.trans (Real.exp_le_exp.mpr _)
  change _ ≤ -(a*(1-d))*N
  nlinarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hd.le)]

theorem board_coupled (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) {a : ℝ}
    (hd : (AtomicBridge.atomMass μ).toReal < 1) :
    ∃ k : ℕ, (cellCoupling μ (Fin (n+1) × Fin (n+1))).real
      {w | 2*Real.sqrt ((n+1:ℕ):ℝ)*Real.exp (-(a*(1-(AtomicBridge.atomMass μ).toReal))*(n+1:ℕ)) <
        dist (scoreMap (smoothLaw μ k) (n+1) (smoothDraw k w))
          (scoreMap μ (n+1) (baseDraw w))} ≤
      (law μ (n+1) (n+1)).real (MixedUniqueness.strongBoard (n+1) a)ᶜ +
        Real.exp (-(a*(1-(AtomicBridge.atomMass μ).toReal))*(n+1:ℕ)) := by
  let N := n+1
  let P := cellCoupling μ (Fin N × Fin N)
  let δ := Real.exp (-(a*(1-(AtomicBridge.atomMass μ).toReal))*N)
  let bad := (MixedUniqueness.strongBoard N a)ᶜ
  let D := baseDraw ⁻¹' toMeasurable (law μ N N) bad
  let E := fun k : ℕ => {w | 2*Real.sqrt N*δ <
    dist (scoreMap (smoothLaw μ k) N (smoothDraw k w)) (scoreMap μ N (baseDraw w))}
  have hm k : MeasurableSet (E k) := measurableSet_lt measurable_const
    (((scoreMap_meas _ _).comp (smoothDraw_preserving μ k).measurable).dist
      ((scoreMap_meas _ _).comp (baseDraw_preserving μ).measurable))
  have hD : P.real D = (law μ N N).real bad := by
    change (P (baseDraw ⁻¹' toMeasurable (law μ N N) bad)).toReal = _
    rw [(baseDraw_preserving μ).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]
    rfl
  have each (w) (hw : w ∉ D) : ∀ᶠ k in atTop, w ∉ E k := by
    let b := baseDraw w
    have wb : b ∈ MixedUniqueness.strongBoard N a := by
      by_contra h; exact hw (subset_toMeasurable _ _ h)
    obtain ⟨v₀,p₀,q₀,hu,hp,hq,er,ec,card,sz⟩ := wb
    obtain ⟨rfl,rfl,rfl⟩ := eq_of_unique (A := readBoard b) hu hp hq
    have S := supports_stable hu (smoothDraw_limit w) er ec
    have F := pass_stability μ hu (smoothDraw_limit w) (ε := δ) (Real.exp_pos _)
    have dc := jump_small μ hd sz
    rw [←card] at sz
    have dr := jump_small μ hd sz
    filter_upwards [S,F] with k hK hf
    have Keq : K (readBoard (smoothDraw k w)) = K (readBoard b) := congrArg Finset.card hK.1
    change ¬ 2*Real.sqrt N*δ < dist _ _
    rw [not_lt,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [scoreMap,stateScores,boardState]
    rw [Keq,coordinate_distance (Nat.succ_pos n),coordinate_distance (Nat.succ_pos n)]
    apply max_le
    · have bnd := hf.1.trans (add_le_add_right dc δ)
      nlinarith [mul_le_mul_of_nonneg_left bnd (Real.sqrt_nonneg (N:ℝ))]
    · have bnd := hf.2.trans (add_le_add_right dr δ)
      nlinarith [mul_le_mul_of_nonneg_left bnd (Real.sqrt_nonneg (N:ℝ))]
  obtain ⟨k,hk⟩ := (eventual_probability_le P E hm D each (ε := δ) (Real.exp_pos _)).exists
  exact ⟨k,hD ▸ hk⟩

theorem levy_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} {m q : Measure E} [IsProbabilityMeasure m] [IsProbabilityMeasure q]
    (pm : MeasurePreserving X P m) (pq : MeasurePreserving Y P q) (r t : ℝ) (hr : 0≤r) (ht : 0≤t)
    (bd : P.real {w | r < dist (X w) (Y w)} ≤ t) : levyProkhorovDist m q ≤ max r t := by
  apply levyProkhorovDist_le_of_forall_le _ _ (hr.trans (le_max_left _ _))
  intro ε B hε hB
  rw [←pm.measure_preimage hB.nullMeasurableSet,
    ←pq.measure_preimage isOpen_thickening.measurableSet.nullMeasurableSet]
  have inc : X ⁻¹' B ⊆ Y ⁻¹' thickening ε B ∪ {w | r < dist (X w) (Y w)} := by
    intro w hw
    by_cases dis : r < dist (X w) (Y w)
    · exact Or.inr dis
    · exact Or.inl (mem_thickening_iff.mpr ⟨X w,hw,(dist_comm _ _).trans_lt
        ((le_of_not_gt dis).trans_lt ((le_max_left _ _).trans_lt hε))⟩)
  refine (measure_mono inc).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (ht.trans ((le_max_right _ _).trans hε.le))).mpr
    (bd.trans ((le_max_right _ _).trans hε.le))

/-- Any positive diffuse component suffices when the probability of failure
of the linear-size strictly complementary unique saddle tends to zero. -/
theorem fixed_score_clt_of_strong_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (AtomicBridge.atomMass μ).toReal < 1)
    (a : ℝ) (ha : 0<a)
    (strong : Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
      (MixedUniqueness.strongBoard (n+1) a)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ))) := by
  let c := a*(1-(AtomicBridge.atomMass μ).toReal)
  have hc : 0<c := mul_pos ha (sub_pos.mpr hd)
  choose k hk using (fun n => board_coupled μ n (a := a) hd)
  let N := fun n : ℕ => n+1
  let ν := fun n => smoothLaw μ (k n)
  let r := fun n => 2*Real.sqrt (N n)*Real.exp (-c*N n)
  let t := fun n => (law μ (N n) (N n)).real (MixedUniqueness.strongBoard (N n) a)ᶜ + Real.exp (-c*N n)
  have bd (n : ℕ) : levyProkhorovDist (boardScoreLaw (ν n) (N n)).toMeasure
      (boardScoreLaw μ (N n)).toMeasure ≤ max (r n) (t n) := by
    have ps := smoothDraw_preserving (I := Fin (N n) × Fin (N n)) μ (k n)
    have pb := baseDraw_preserving (I := Fin (N n) × Fin (N n)) μ
    have map (m : Measure ℝ) [IsProbabilityMeasure m] : MeasurePreserving (scoreMap m (N n))
        (law m (N n) (N n)) (boardScoreLaw m (N n)).toMeasure := ⟨scoreMap_meas _ _,rfl⟩
    apply levy_coupling _ ((map (ν n)).comp ps) ((map μ).comp pb) (r n) (t n)
    · dsimp [r]; positivity
    · exact add_nonneg measureReal_nonneg (Real.exp_pos _).le
    · exact hk n
  have grow : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have exp0 (s : ℝ) (hs : 0<s) : Tendsto (fun n => Real.exp (-s*N n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hs)
  have rt : Tendsto r atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) c hc).comp grow).const_mul 2
    simpa [r,Real.sqrt_eq_rpow,Function.comp_def,mul_assoc] using h
  have tt : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_add] using strong.add (exp0 c hc)
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := ℝ×ℝ)
  have tri := triangular_fixed_clt ν (fun n => SmoothedTightWitness.smoothed_symmetric μ sym _)
  apply e.symm.continuous.continuousAt.tendsto.comp
    ((e.continuous.continuousAt.tendsto.comp tri).congr_dist ?_)
  apply squeeze_zero (fun _ => dist_nonneg) bd
  simpa using rt.max tt

theorem fixed_score_clt_of_strong (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (AtomicBridge.atomMass μ).toReal < 1)
    (a : ℝ) (ha : 0<a) (strong : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0<N →
      (law μ N N).real (MixedUniqueness.strongBoard N a)ᶜ ≤ C*Real.exp (-c*N)) :
    Tendsto (fun n : ℕ => boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ))) := by
  obtain ⟨c,hc,C,_,H⟩ := strong
  apply fixed_score_clt_of_strong_tendsto μ sym hd a ha
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => H _ (Nat.succ_pos n))
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,neg_mul,mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hc)).const_mul C

/-- In a genuine N-by-N iid square, a symmetric law with total atomic
mass below 1/2 has the same bivariate score limit as any atomless law. -/
theorem mixed_fixed_score_clt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (AtomicBridge.atomMass μ).toReal < 1/2) :
    Tendsto (fun n : ℕ => boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ))) := by
  let a := ((AtomicBridge.atomMass μ).toReal+(1/2))/2
  have ha : (AtomicBridge.atomMass μ).toReal < a := by dsimp [a]; linarith
  have ha' : a < 1/2 := by dsimp [a]; linarith
  exact fixed_score_clt_of_strong μ sym (by linarith) a (ENNReal.toReal_nonneg.trans_lt ha)
    (MixedUniqueness.exponential_strong μ sym a ha ha')

end GameUniqueness.PoissonBridge
