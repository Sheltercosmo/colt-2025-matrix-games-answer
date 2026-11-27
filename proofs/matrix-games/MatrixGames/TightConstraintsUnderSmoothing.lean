import MatrixGames.SupportConcentration
import MatrixGames.TightConstraintsOnOptimalFaces
import Mathlib.Probability.Distributions.Gaussian

/-! Smooth the entries of a finite iid game on one coupled probability
space. Uniform bounds for complements of closed events transfer to the
unsmoothed model, including arbitrary atoms. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
namespace GameUniqueness.SmoothedTightWitness
open ActualDeletion ActualSupport Selector

private def addNoise (ε : ℝ) (u : ℝ × ℝ) := u.1 + ε*u.2

private theorem addNoise_meas (ε : ℝ) : Measurable (addNoise ε) :=
  measurable_fst.add (measurable_const.mul measurable_snd)

/-- The real law of a cell plus an independent standard Gaussian times ε. -/
noncomputable def smoothed (μ : Measure ℝ) (ε : ℝ) :=
  (μ.prod (gaussianReal 0 1)).map (addNoise ε)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) :
    IsProbabilityMeasure (smoothed μ ε) := isProbabilityMeasure_map (addNoise_meas ε).aemeasurable

theorem smoothed_symmetric (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (ε : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (smoothed μ ε) (smoothed μ ε) := by
  have hg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg,?_⟩
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
  let mp : MeasurePreserving (addNoise ε) (μ.prod (gaussianReal 0 1)) (smoothed μ ε) :=
    ⟨addNoise_meas _,rfl⟩
  refine ⟨measurable_neg,?_⟩
  rw [smoothed,Measure.map_map measurable_neg (addNoise_meas _)]
  have he : (fun x : ℝ => -x) ∘ addNoise ε =
      addNoise ε ∘ Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x) := by
    funext u; simp [Function.comp_def,addNoise,add_comm]
  rw [he]
  exact (mp.comp (sym.prod hg)).map_eq

theorem smoothed_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (he : ε ≠ 0) :
    NoAtoms (smoothed μ ε) := by
  constructor
  intro a
  rw [smoothed,Measure.map_apply (addNoise_meas _) (measurableSet_singleton a),
    Measure.prod_apply ((addNoise_meas ε) (measurableSet_singleton a))]
  have row (x : ℝ) : gaussianReal 0 1 ((Prod.mk x) ⁻¹' ((addNoise ε) ⁻¹' {a})) = 0 := by
    apply measure_mono_null (t := {((a-x)/ε)})
    · intro y hy
      change x+ε*y = a at hy
      change y = (a-x)/ε
      exact (eq_div_iff he).2 (by linarith)
    · exact gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton _)
  simp only [row,lintegral_zero]

private theorem open_limit {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (X₀ : Ω → E) (G : Set E) (hG : IsOpen G)
    (lim : ∀ w, Tendsto (fun k => X k w) atTop (𝓝 (X₀ w)))
    (c : ℝ≥0∞) (bd : ∀ k, P (X k ⁻¹' G) ≤ c) : P (X₀ ⁻¹' G) ≤ c := by
  let U := fun k : ℕ => {w | ∀ j ≥ k, X j w ∈ G}
  have inc : X₀ ⁻¹' G ⊆ ⋃ k, U k := by
    intro w hw
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((lim w) (hG.mem_nhds hw))
    exact mem_iUnion.mpr ⟨k,hk⟩
  have hm : Monotone U := fun _ _ hk _ hw j hj => hw j (hk.trans hj)
  apply (measure_mono inc).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun k => (measure_mono (show U k ⊆ X k ⁻¹' G from fun w hw => hw k le_rfl)).trans (bd k)

/-- Portmanteau's one-sided implication on an explicit iid cell coupling.
Every symmetric atomless-law bound on an open board event transfers to
every symmetric cell law. No moment or anti-concentration input is used. -/
theorem open_iid_bound {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (G : Set (I → ℝ)) (hG : IsOpen G)
    {c : ℝ} (hc : 0 ≤ c)
    (bounds : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν],
      MeasurePreserving (fun x : ℝ => -x) ν ν → (Measure.pi (fun _ : I => ν)).real G ≤ c) :
    (Measure.pi (fun _ : I => μ)).real G ≤ c := by
  let γ := gaussianReal 0 1
  let P := Measure.pi (fun _ : I => μ.prod γ)
  let t := fun k : ℕ => ((k+1:ℕ):ℝ)⁻¹
  let X := fun k (w : I → ℝ × ℝ) i => addNoise (t k) (w i)
  let X₀ := fun (w : I → ℝ × ℝ) i => (w i).1
  have x0 : MeasurePreserving X₀ P (Measure.pi fun _ : I => μ) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_fst,by simp⟩
  have xk (k : ℕ) : MeasurePreserving (X k) P (Measure.pi fun _ : I => smoothed μ (t k)) :=
    measurePreserving_pi _ _ fun _ => ⟨addNoise_meas _,rfl⟩
  have l0 : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have lim (w : I → ℝ × ℝ) : Tendsto (fun k => X k w) atTop (𝓝 (X₀ w)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [X,X₀,addNoise,zero_mul,add_zero] using
      (tendsto_const_nhds (x := (w i).1)).add (l0.mul_const (w i).2)
  have bd (k : ℕ) : P (X k ⁻¹' G) ≤ ENNReal.ofReal c := by
    rw [(xk k).measure_preimage hG.measurableSet.nullMeasurableSet]
    letI : NoAtoms (smoothed μ (t k)) := smoothed_noAtoms μ (by dsimp [t]; positivity)
    exact (ENNReal.le_ofReal_iff_toReal_le (by simp) hc).2
      (bounds (smoothed μ (t k)) (smoothed_symmetric μ sym _))
  have h := open_limit P X X₀ G hG lim (ENNReal.ofReal c) bd
  rw [x0.measure_preimage hG.measurableSet.nullMeasurableSet] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (by simp) hc).1 h

/-- A closed event containing every saddle with sufficiently large supports
inherits the exact dimension-explicit support-concentration constants. -/
theorem closed_saddle_witness (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (hhalf : a < 1/2)
    (W : Set (Flat n n)) (hW : IsClosed W)
    (enter : ∀ (b : Flat n n) (v : ℝ) (p q : Fin n → ℝ),
      RowOptimalAt (readBoard b) v p → ColOptimalAt (readBoard b) v q →
      ⌈a*n⌉₊ ≤ (support p).card → ⌈a*n⌉₊ ≤ (support q).card → b ∈ W) :
    (law μ n n).real Wᶜ ≤ 4*Real.exp (1/4-(n:ℝ)*(1/2-a)^2/16) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply open_iid_bound μ sym _ hW.isOpen_compl (by positivity)
  intro ν _ _ hsym
  have inc : Wᶜ ≤ᵐ[law ν n n] {b | 1/2-a ≤ |(K (readBoard b):ℝ)/n-1/2|} := by
    filter_upwards [iid_atomless_unique_equal_support (R := Fin n) (C := Fin n) ν] with b h
    intro hb
    obtain ⟨v,hu,p,q,hp,hq,he⟩ := h
    obtain ⟨_,heq,_⟩ := eq_of_unique (A := readBoard b) hu hp hq
    have hh : ¬ ⌈a*n⌉₊ ≤ (support p).card := fun u => hb (enter b v p q hp hq u (he ▸ u))
    have hlt : ((support p).card:ℝ) < a*n := lt_of_not_ge (fun H => hh (Nat.ceil_le.2 H))
    have hn' : 0 < (n:ℝ) := by positivity
    have hk : (K (readBoard b):ℝ)/n ≤ a := (div_le_iff₀ hn').2 (by
      change ((support (Selector.p (readBoard b))).card:ℝ) ≤ _
      rw [heq]; exact hlt.le)
    change 1/2-a ≤ |(K (readBoard b):ℝ)/n-1/2|
    exact (by linarith : 1/2-a ≤ -((K (readBoard b):ℝ)/n-1/2)).trans (neg_le_abs _)
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)).trans
  exact SupportConcentration.iid_support_concentration ν hsym n hn (1/2-a) (by linarith) (by linarith)

/-- Without any moment or atom assumption, both players admit optimal
strategies with at least `ceil(a*n)` tight opposite pure constraints,
outside the displayed exponentially small exceptional event. -/
theorem iid_tight_witness (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (hhalf : a < 1/2) :
    (law μ n n).real (TightFace.witness n ⌈a*n⌉₊)ᶜ ≤
      4*Real.exp (1/4-(n:ℝ)*(1/2-a)^2/16) :=
  closed_saddle_witness μ sym n hn a ha hhalf _ (TightFace.closed_witness _ _)
    (fun _ _ _ _ hp hq hpk hqk => TightFace.mem_of_supports hp hq hpk hqk)

end GameUniqueness.SmoothedTightWitness
