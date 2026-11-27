import MatrixGames.SignedAtomHitFrequency
import MatrixGames.MixedSingularityAndTieDecay
import MatrixGames.IndependentConstraintSurplus
import MatrixGames.WinningSupportLowerBound

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

def smallLong (N K : ℕ) (a : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    (support q).card ≤ K ∧ a*N ≤ ((tightRows A v q).card:ℝ)}

private def smallLongNonzero (N K : ℕ) (a : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    v ≠ 0 ∧ (support q).card ≤ K ∧ a*N ≤ ((tightRows A v q).card:ℝ)}

/-- At a nonzero value, a symmetric point hit has probability at most d/2.
A fixed basis is independent of the remaining rows. Its row and column
masks both have small entropy when the support is small. -/
private theorem nonzero_small_long (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ) (ha : (atomMass μ).toReal/2 < a) :
    ∃ δ > 0, ∃ c > 0, ∀ n K : ℕ, (K:ℝ) ≤ δ*(n+1) →
      (iidColumns μ (n+1)).real (smallLongNonzero (n+1) K a) ≤ Real.exp (-c*(n+1)) := by
  let θ := (atomMass μ).toReal/2
  let b := (θ+a)/2
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have ha' : θ < a := ha
  have hb : θ < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  obtain ⟨c,hc,H⟩ := frequent_bound θ b hθ hb
  obtain ⟨δ,hδ,Hδ⟩ := small_entropy (c/8) (by positivity)
  let s := min δ (min (1/2:ℝ) (a-b))
  have hs : 0 < s := lt_min hδ (lt_min (by norm_num) (sub_pos.mpr hba))
  refine ⟨s,hs,c/4,by positivity,?_⟩
  intro n K hK
  let N := n+1
  let U := Fin N
  let ν := Measure.pi fun _ : U => μ
  let P := iidColumns μ N
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  let B := maskBall (∅ : Finset U) K
  let Hit : Set (((U → ℝ) × ℝ) × (U → ℝ)) := {z | rowDot z.2 z.1.1 = z.1.2}
  have hm : MeasurableSet Hit := by
    apply measurableSet_eq_fun _ (measurable_snd.comp measurable_fst)
    apply Finset.measurable_sum
    exact fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
  let D (k : Finset U × Finset U) := frequent ν k.1 k.2 k.1ᶜ Hit θ b
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hK' : (K:ℝ) ≤ s*N := by simpa [N] using hK
  have hKhalf := hK'.trans (mul_le_mul_of_nonneg_right
    ((min_le_right δ _).trans (min_le_left (1/2:ℝ) (a-b))) hN)
  have hKgap := hK'.trans (mul_le_mul_of_nonneg_right
    ((min_le_right δ _).trans (min_le_right (1/2:ℝ) (a-b))) hN)
  have hball : (B.card:ℝ) ≤ Real.exp ((c/8)*N) := Hδ N K ∅
    (hK'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN))
  have emp (I : Finset U) : symmDiff I ∅ = I := symmDiff_bot I
  have incl : smallLongNonzero N K a ⊆ ⋃ k ∈ B ×ˢ B,D k := by
    rintro A ⟨v,p,q,hp,hq,hv,hsize,ht⟩
    obtain ⟨I,hI,hcard,hpack⟩ := BasisTests.recover hp hq
    have hmem₁ : I ∈ B := by simpa [B,maskBall,emp,hcard] using hsize
    have hmem₂ : support q ∈ B := by simpa [B,maskBall,emp] using hsize
    refine mem_iUnion₂.mpr ⟨(I,support q),mem_product.mpr ⟨hmem₁,hmem₂⟩,?_⟩
    change ν.real {r | (pack (I,support q) A,r) ∈ Hit} ≤ θ ∧ _
    constructor
    · rw [hpack]
      obtain ⟨j,hj⟩ : ∃ j, 0 < q j := by
        by_contra hn
        have hsum := sum_nonpos (s := univ) (fun j _ => le_of_not_gt (fun h => hn ⟨j,h⟩))
        linarith [hq.1.1.2]
      exact signed_atom_le_half μ sym q j hj.ne' v hv
    · change b*(Iᶜ.card:ℝ) ≤ ((Iᶜ.filter (fun i => (pack (I,support q) A,A i) ∈ Hit)).card:ℝ)
      rw [hpack]
      have incl' : tightRows A v q \ I ⊆ Iᶜ.filter (fun i => ((q,v),A i) ∈ Hit) := by
        intro i hi
        obtain ⟨ht,hn⟩ := mem_sdiff.mp hi
        exact mem_filter.mpr ⟨mem_compl.mpr hn,(mem_filter.mp ht).2⟩
      have hh := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card incl')
      rw [card_sdiff hI,Nat.cast_sub (Finset.card_le_card hI)] at hh
      have kk := Nat.cast_le (α := ℝ).mpr (hcard.le.trans hsize)
      have cc : (Iᶜ.card:ℝ) ≤ N := by exact_mod_cast ((card_le_univ Iᶜ).trans_eq (Fintype.card_fin N))
      have hc' := mul_le_mul_of_nonneg_left cc (hθ.trans hb.le)
      linarith
  have hD (k : Finset U × Finset U) (hk : k ∈ B ×ˢ B) :
      P.real (D k) ≤ Real.exp (-(c/2)*(N:ℝ)) := by
    have HB := H U U ν k.1 k.2 k.1ᶜ disjoint_compl_right Hit hm
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top HB
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hh
    apply hh.trans (Real.exp_le_exp.mpr _)
    have hk₁ : k.1.card ≤ K := by simpa [B,maskBall,emp] using (mem_product.mp hk).1
    have hn := Nat.cast_le (α := ℝ).mpr hk₁
    have hN' : k.1.card ≤ N := (card_le_univ k.1).trans_eq (Fintype.card_fin N)
    rw [card_compl,Fintype.card_fin,Nat.cast_sub hN']
    nlinarith [mul_le_mul_of_nonneg_left (hn.trans hKhalf) hc.le]
  have hu := (measureReal_mono (μ := P) incl).trans
    ((measureReal_biUnion_finset_le (μ := P) _ _).trans (sum_le_sum hD))
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul] at hu
  change P.real (smallLongNonzero N K a) ≤ Real.exp (-(c/4)*((n:ℝ)+1))
  apply hu.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hball hball (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  simp [N]
  ring

/-- An actual optimal column vertex with at least aN tight rows has at
least δN positive entries outside an exponentially rare event, whenever
the total scalar atom mass is below one and a exceeds half that mass. -/
theorem small_long_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ) (ha : (atomMass μ).toReal/2 < a)
    (hd : (atomMass μ).toReal < 1) :
    ∃ δ > 0, ∃ c > 0, ∀ n K : ℕ, (K:ℝ) ≤ δ*(n+1) →
      (iidColumns μ (n+1)).real (smallLong (n+1) K a) ≤ 2*Real.exp (-c*(n+1)) := by
  have hD : atomMass μ < 1 := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top μ (atomSet μ)) ENNReal.one_ne_top).mp
    simpa using hd
  obtain ⟨s₁,hs₁,c₁,hc₁,H₁⟩ := WinningSupport.sparse_exponential μ sym
    (fun x => (singleton_le_atomMass μ x).trans_lt hD)
  obtain ⟨s₂,hs₂,c₂,hc₂,H₂⟩ := nonzero_small_long μ sym a ha
  refine ⟨min s₁ s₂,lt_min hs₁ hs₂,min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  intro n K hk
  let N := n+1
  let P := iidColumns μ N
  haveI : IsProbabilityMeasure P := by dsimp [P,N,iidColumns]; infer_instance
  have cover : smallLong N K a ⊆ WinningSupport.sparseWinner N K ∪ smallLongNonzero N K a := by
    rintro A ⟨v,p,q,hp,hq,hk,ht⟩
    by_cases hv : v=0
    · exact Or.inl ⟨v,p,q,hp,hq,hv.le,hk⟩
    · exact Or.inr ⟨v,p,q,hp,hq,hv,hk,ht⟩
  have hN : 0 ≤ (n:ℝ)+1 := by positivity
  have h₁ := H₁ n K (hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN))
  have h₂ := H₂ n K (hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN))
  have h₁' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) hN)
  have h₂' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) hN)
  exact (measureReal_mono (μ := P) cover).trans ((measureReal_union_le (μ := P) _ _).trans
    ((add_le_add (h₁.trans h₁') (h₂.trans h₂')).trans_eq (by ring)))

def largeGap (N G : ℕ) (a : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    (support q).card + G < (tightRows A v q).card ∧ a*N ≤ ((tightRows A v q).card:ℝ)}

/-- For every actual optimal vertex with a positive fraction of tight rows,
the surplus number of tight rows is bounded by a dimension-free integer
outside an exponentially rare event. Applies to every symmetric mixed law. -/
theorem large_gap_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ) (ha : (atomMass μ).toReal/2 < a)
    (hd : (atomMass μ).toReal < 1) :
    ∃ G : ℕ, ∃ c > 0, ∀ n : ℕ, (iidColumns μ (n+1)).real (largeGap (n+1) G a) ≤
      3*Real.exp (-c*(n+1)) := by
  obtain ⟨δ,hδ,e,he,Hs⟩ := small_long_exponential μ sym a ha hd
  let d := (atomMass μ).toReal
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one hd₀ hd
  obtain ⟨K,hK⟩ := (dec.eventually_lt_const (by norm_num : (0:ℝ) < 1/16)).exists
  have base : 8*d^K ≤ 1/2 := by linarith
  obtain ⟨G,hG⟩ := exists_nat_gt ((K:ℝ)/δ)
  have cap : (K:ℝ) ≤ δ*G := (mul_comm δ (G:ℝ)) ▸ ((div_lt_iff₀ hδ).mp hG).le
  let c := min e (Real.log 2)
  have hc : 0 < c := lt_min he (Real.log_pos (by norm_num))
  refine ⟨G,c,hc,?_⟩
  intro n
  let N := n+1
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  let L := ⌊δ*(N:ℝ)⌋₊
  have hl : (L:ℝ) ≤ δ*((n:ℝ)+1) := by simpa [N,L] using Nat.floor_le (mul_nonneg hδ.le hn)
  have inc : largeGap N G a ⊆ smallLong N L a ∪ heavySurplus n (K*N) := by
    rintro A ⟨v,p,q,hp,hq,hgap,ht⟩
    by_cases hlo : (support q).card ≤ L
    · exact Or.inl ⟨v,p,q,hp,hq,hlo,ht⟩
    · let k := (support q).card
      let t := (tightRows A v q).card
      have h₀ : δ*(N:ℝ) ≤ k := (Nat.lt_floor_add_one _).le.trans
        (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hlo))
      have hgr : (G:ℝ) ≤ ((t-k:ℕ):ℝ) := by exact_mod_cast (show G ≤ t-k by omega)
      have hmul := mul_le_mul h₀ hgr (Nat.cast_nonneg G) (Nat.cast_nonneg k)
      have hcost : (K:ℝ)*N ≤ (k:ℝ)*((t-k:ℕ):ℝ) :=
        (mul_le_mul_of_nonneg_right cap hn).trans ((by ring : δ*G*(N:ℝ) = δ*N*G).le.trans hmul)
      exact Or.inr ⟨v,p,q,hp,hq,by omega,by exact_mod_cast hcost⟩
  have hh : P.real (heavySurplus n (K*N)) ≤ (1/2:ℝ)^N := by
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.pow_ne_top (measure_ne_top μ (atomSet μ)))) (heavySurplus_le μ n (K*N))
    apply H.trans
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow]
    change ((8:ℝ≥0∞).toReal)^N*d^(K*N) ≤ (1/2:ℝ)^N
    rw [pow_mul,←mul_pow]
    norm_num
    exact pow_le_pow_left₀ (by positivity) base N
  have hex : (1/2:ℝ)^N ≤ Real.exp (-c*(N:ℝ)) := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; ring,
      ←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right e (Real.log 2)) hn]
  have hs : P.real (smallLong N L a) ≤ 2*Real.exp (-e*(N:ℝ)) := by simpa [N] using Hs n L hl
  have hs' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left e (Real.log 2))) hn)
  have H := (measureReal_mono (μ := P) inc).trans ((measureReal_union_le (μ := P) _ _).trans
    (add_le_add (hs.trans (mul_le_mul_of_nonneg_left hs' (by norm_num))) (hh.trans hex)))
  apply H.trans_eq
  simp [N,c]
  ring

end GameUniqueness.AtomicBridge
