import MatrixGames.TightConstraintsUnderSmoothing

/-! A genuinely atomic fixed-board consequence: with high probability a
single optimal saddle pair has both support sizes at most n/2+O(sqrt n). -/
namespace GameUniqueness.PoissonBridge
open Set Filter MeasureTheory Selector ActualSupport ActualDeletion
open scoped BigOperators Topology

def smallPair (n d : ℕ) : Set (Flat n n) :=
  {z | ∃ v p q, RowOptimalAt (readBoard z) v p ∧ ColOptimalAt (readBoard z) v q ∧
    (support p).card ≤ d ∧ (support q).card ≤ d}

abbrev Pair (n : ℕ) := stdSimplex ℝ (Fin n) × stdSimplex ℝ (Fin n)
abbrev Z (n : ℕ) := Flat n n × Pair n

def compatible {n : ℕ} (z : Z n) := ∀ i j,
  rowPay (readBoard z.1) z.2.2.val i ≤ colPay (readBoard z.1) z.2.1.val j

theorem closed_compatible (n : ℕ) : IsClosed {z : Z n | compatible z} := by
  have eq : {z : Z n | compatible z} = ⋂ i, ⋂ j,
      {z : Z n | rowPay (readBoard z.1) z.2.2.val i ≤ colPay (readBoard z.1) z.2.1.val j} := by
    ext z; simp [compatible]
  rw [eq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ ?_
  · unfold rowPay readBoard
    exact continuous_finset_sum _ fun k _ => ((continuous_apply (i,k)).comp continuous_fst).mul
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd.snd))
  · unfold colPay readBoard
    exact continuous_finset_sum _ fun k _ => ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd.fst)).mul
      ((continuous_apply (k,j)).comp continuous_fst)

/-- Positive coordinates may disappear in the limit; requiring only an
upper bound on their number is a closed condition on actual saddle pairs. -/
theorem closed_smallPair (n d : ℕ) [Nonempty (Fin n)] : IsClosed (smallPair n d) := by
  classical
  let L := {I : Finset (Fin n) // I.card≤d}
  let C := fun (I J : L) => {z : Z n | compatible z} ∩
    (⋂ i ∉ I.val, {z : Z n | z.2.1.val i=0}) ∩ (⋂ j ∉ J.val, {z : Z n | z.2.2.val j=0})
  have eq : smallPair n d = ⋃ I : L, ⋃ J : L, Prod.fst '' C I J := by
    ext b
    simp only [mem_iUnion,mem_image]
    constructor
    · rintro ⟨v,p,q,hp,hq,dp,dq⟩
      let z : Z n := (b,⟨p,hp.1⟩,⟨q,hq.1⟩)
      refine ⟨⟨support p,dp⟩,⟨support q,dq⟩,z,?_,rfl⟩
      change (_ ∧ _) ∧ _
      refine ⟨⟨fun i j => (hq.2 i).trans (hp.2 j),?_⟩,?_⟩
      · simp only [mem_iInter,mem_setOf_eq]; intro i hi
        exact le_antisymm (le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hp.1.1 i)
      · simp only [mem_iInter,mem_setOf_eq]; intro j hj
        exact le_antisymm (le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hq.1.1 j)
    · rintro ⟨I,J,z,hz,rfl⟩
      change (_ ∧ _) ∧ _ at hz
      obtain ⟨⟨hc,hi⟩,hj⟩ := hz
      simp only [mem_iInter,mem_setOf_eq] at hi hj
      let val := Finset.univ.sup' Finset.univ_nonempty (rowPay (readBoard z.1) z.2.2.val)
      refine ⟨val,z.2.1.val,z.2.2.val,⟨z.2.1.property,fun j => Finset.sup'_le _ _ (fun i _ => hc i j)⟩,
        ⟨z.2.2.property,fun i => Finset.le_sup' _ (Finset.mem_univ i)⟩,
        (Finset.card_le_card ?_).trans I.property,(Finset.card_le_card ?_).trans J.property⟩
      · intro i hs
        by_contra h
        exact (Finset.mem_filter.mp hs).2.ne' (hi i h)
      · intro j hs
        by_contra h
        exact (Finset.mem_filter.mp hs).2.ne' (hj j h)
  rw [eq]
  refine isClosed_iUnion_of_finite fun I => isClosed_iUnion_of_finite fun J => isClosedMap_fst_of_compactSpace _ ?_
  refine ((closed_compatible n).inter (isClosed_biInter fun i _ => isClosed_eq ?_ continuous_const)).inter
    (isClosed_biInter fun j _ => isClosed_eq ?_ continuous_const)
  · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd.fst)
  · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd.snd)

/-- For any symmetric iid distribution, even a pure point mass, there are
simultaneous optimal strategies with at most floor((1/2+h)n) positive
coordinates for each player, except with the stated tail probability. -/
theorem iid_smallPair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) (hn : 0<n) (h : ℝ)
    (hh : 0<h) (h1 : h≤1) :
    (law μ n n).real (smallPair n ⌊(1/2+h)*n⌋₊)ᶜ ≤ 4*Real.exp (1/4-(n:ℝ)*h^2/16) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let d := ⌊(1/2+h)*n⌋₊
  apply SmoothedTightWitness.open_iid_bound μ sym _ (closed_smallPair n d).isOpen_compl (by positivity)
  intro ν _ _ hsym
  have sub : (smallPair n d)ᶜ ≤ᵐ[law ν n n] {b | h ≤ |(K (readBoard b):ℝ)/n-1/2|} := by
    filter_upwards [iid_atomless_unique_equal_support (R := Fin n) (C := Fin n) ν] with b hb
    intro bad
    obtain ⟨v,hu,p,q,hp,hq,e⟩ := hb
    obtain ⟨_,pe,_⟩ := eq_of_unique (A := readBoard b) hu hp hq
    have hk : d < (support p).card := lt_of_not_ge fun h => bad ⟨v,p,q,hp,hq,h,e ▸ h⟩
    have hh' := Nat.lt_of_floor_lt hk
    have bound : 1/2+h ≤ (K (readBoard b):ℝ)/n := by
      apply (le_div_iff₀ (show 0<(n:ℝ) by exact_mod_cast hn)).mpr
      simpa [K,pe,d] using hh'.le
    exact (show h ≤ (K (readBoard b):ℝ)/n-1/2 by linarith).trans (le_abs_self _)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans
    (SupportConcentration.iid_support_concentration ν hsym n hn h hh h1)

end GameUniqueness.PoissonBridge
