import MatrixGames.PoissonizedScoreEnsemble
import MatrixGames.PoissonLikelihoodUntilting

/-! Reassembling every support stratum recovers the full fixed-size law
of the actual board, including its pass probabilities, support and value. -/
namespace GameUniqueness.PoissonBridge
open Set MeasureTheory ProbabilityTheory ActualSupport Poissonization Selector ActualDeletion
open scoped ENNReal NNReal Topology

noncomputable def boardState (μ : Measure ℝ) {n : ℕ} (z : Flat n n) : State :=
  (mark μ (readBoard z),K (readBoard z))

theorem measurable_boardState (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    Measurable (boardState μ (n := n)) := by
  have h : Measurable (readBoard (R := Fin n) (C := Fin n)) := by unfold readBoard; fun_prop
  exact ((mark_measurable μ).prodMk measurable_K).comp h

noncomputable def fixedLaw (μ : Measure ℝ) (n : ℕ) : Measure State :=
  (law μ n n).map (boardState μ)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (fixedLaw μ n) :=
  isProbabilityMeasure_map (measurable_boardState μ n).aemeasurable

private def event (μ : Measure ℝ) (n k : ℕ) (D : Set State) : Set (Flat n n) :=
  {z | (mark μ (readBoard z),k) ∈ D ∧ K (readBoard z)=k ∧ colK (readBoard z)=k}

private theorem fixed_partition (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n : ℕ) (hn : 0<n) (D : Set State) (hD : MeasurableSet D) :
    fixedLaw μ n D = ∑' j : ℕ, law μ n n (event μ n (j+1) D) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hm : Measurable (readBoard (R := Fin n) (C := Fin n)) := by unfold readBoard; fun_prop
  have hd : Pairwise (fun i j : ℕ => Disjoint (event μ n (i+1) D) (event μ n (j+1) D)) :=
    fun _ _ hij => disjoint_left.mpr fun _ hi hj => hij (Nat.add_right_cancel (hi.2.1.symm.trans hj.2.1))
  have he (j) : MeasurableSet (event μ n j D) := (((mark_measurable μ).comp hm).prodMk measurable_const hD).inter
    (((measurable_K.comp hm) (measurableSet_singleton j)).inter ((measurable_colK.comp hm) (measurableSet_singleton j)))
  rw [fixedLaw,Measure.map_apply (measurable_boardState μ n) hD,←measure_iUnion hd (fun i => he (i+1))]
  apply measure_congr
  filter_upwards [iid_atomless_unique_equal_support (R := Fin n) (C := Fin n) μ] with z hz
  obtain ⟨v,hv,p₀,q₀,hp,hq,hcard⟩ := hz
  let A := readBoard z
  obtain ⟨_,hr,hc⟩ := eq_of_unique (A := A) hv hp hq
  have eq : K A=colK A := by change (support _).card=(support _).card; rw [hr,hc,hcard]
  have positive : ∃ j, 0 < p A j := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    linarith [(optimal A).1.1.2]
  obtain ⟨j,hj⟩ := positive
  have hk : 0<K A := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  apply propext
  change (mark μ A,K A) ∈ D ↔ z ∈ ⋃ j : ℕ, event μ n (j+1) D
  rw [mem_iUnion]
  constructor
  · intro h
    refine ⟨K A-1,?_⟩
    change (mark μ A,K A-1+1) ∈ D ∧ K A=_ ∧ colK A=_
    rw [show K A-1+1=K A by omega]
    exact ⟨h,rfl,eq.symm⟩
  · rintro ⟨j,h⟩
    change (mark μ A,j+1) ∈ D ∧ K A=j+1 ∧ _ at h
    rw [h.2.1]; exact h.1

noncomputable def stateWeight (n : ℕ) (z : State) : ℝ := ambientWeight n z.2 z.1.1 z.1.2.1

theorem measurable_stateWeight (n : ℕ) : Measurable (stateWeight n) := by
  apply measurable_from_prod_countable; intro k
  unfold stateWeight ambientWeight likelihood
  by_cases h : k≤n
  · simp only [h,if_true,poissonPMFReal]; fun_prop
  · simp [h]

private theorem weight_coe (n k : ℕ) (hn : 0<n) (hk : k≤n) (m : Mark) :
    ENNReal.ofReal (stateWeight n (m,k)) =
      poissonPMF ((n:ℝ≥0)*m.1) (n-k) * poissonPMF ((n:ℝ≥0)*m.2.1) (n-k) /
      (poissonPMF n n)^2 := by
  rw [stateWeight,ambientWeight,if_pos hk,likelihood,ENNReal.ofReal_div_of_pos
    (sq_pos_of_pos (poissonPMFReal_pos (by exact_mod_cast hn))),
    ENNReal.ofReal_pow poissonPMFReal_nonneg,ENNReal.ofReal_mul poissonPMFReal_nonneg]
  rfl

theorem recover_fixed_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) (hn : 0<n) :
    (ensemble μ n n).withDensity (fun z => ENNReal.ofReal (stateWeight n z)) = fixedLaw μ n := by
  classical
  ext D hD
  let g := D.indicator (fun z => ENNReal.ofReal (stateWeight n z))
  have hg : Measurable g := (measurable_stateWeight n).ennreal_ofReal.indicator hD
  rw [withDensity_apply _ hD,←lintegral_indicator hD]
  change ∫⁻ z, g z ∂ensemble μ n n = _
  rw [lintegral_ensemble μ _ _ _ hg,fixed_partition μ n hn D hD]
  apply tsum_congr
  intro j
  let k := j+1
  have kpos : 0<k := Nat.succ_pos j
  let Dk := (fun m : Mark => (m,k)) ⁻¹' D
  have hd : MeasurableSet Dk := (measurable_id.prodMk measurable_const) hD
  let E := (mark (R := Fin k) (C := Fin k) μ) ⁻¹' Dk
  have hm : MeasurableSet E := (mark_measurable μ) hd
  have restrict_eq : E ∩ markedCore μ univ = markedCore μ Dk := by
    ext A; simp [E,markedCore]; tauto
  have gi (A : Board (Fin k) (Fin k)) : density n n (mark μ A,k)*g (mark μ A,k) =
      E.indicator (fun A => density n n (mark μ A,k)*ENNReal.ofReal (stateWeight n (mark μ A,k))) A := by
    by_cases h : (mark μ A,k) ∈ D
    · simp [E,Dk,g,h]
    · simp [E,Dk,g,h]
  change (∫⁻ A in markedCore μ univ, density n n (mark μ A,k)*g (mark μ A,k) ∂iid μ (Fin k) (Fin k)) =
    law μ n n (event μ n k D)
  simp_rw [gi]
  rw [lintegral_indicator hm,Measure.restrict_restrict hm,restrict_eq]
  by_cases hk : k≤n
  · let u := n-k
    have d : k+u=n := Nat.add_sub_of_le hk
    have H := fixed_square_cell μ k u kpos Dk hd (n:ℝ≥0) (by exact_mod_cast hn)
    rw [canonical_cell_marked μ k u u kpos Dk hd,d] at H
    change law μ n n (event μ n k D) = _ at H
    rw [H]
    simp_rw [weight_coe n k hn hk,div_eq_mul_inv]
    have hpn : poissonPMF (n:ℝ≥0) n ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (poissonPMFReal_pos (by exact_mod_cast hn))).ne'
    rw [←lintegral_mul_const' _ _ (by simp [hpn])]
    apply lintegral_congr
    intro A
    dsimp only [density,u]
    ac_rfl
  · have empty : event μ n k D = ∅ := by
      ext z; simp only [mem_empty_iff_false,iff_false]; intro hz
      have hr := hz.2.1
      change (support _).card=k at hr
      have hc := Finset.card_le_univ (support (p (readBoard z)))
      simp only [Fintype.card_fin] at hc; omega
    simp [stateWeight,ambientWeight,hk,empty]

end GameUniqueness.PoissonBridge
