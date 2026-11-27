import MatrixGames.AtomicAffineCircuits
import MatrixGames.SmallSupportConstraintSurplus

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

def atomBlocks (μ : Measure ℝ) (N L : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ I J : Finset (Fin N), L ≤ I.card*J.card ∧ ∀ i ∈ I, ∀ j ∈ J, A i j ∈ atomSet μ}

/-- Uniform bound for existence of an all-atomic rectangular subarray.
Each of the two index masks costs at most 2^N. -/
theorem atomBlocks_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (N L : ℕ) :
    iidColumns μ N (atomBlocks μ N L) ≤ (4:ℝ≥0∞)^N*(atomMass μ)^L := by
  let U := Fin N
  let ν := Measure.pi fun _ : U => μ
  let D (J : Finset U) := Set.univ.pi (fun j => if j ∈ J then atomSet μ else Set.univ)
  let E (I J : Finset U) := Set.univ.pi (fun i => if i ∈ I then D J else Set.univ)
  have mass₁ (J : Finset U) : ν (D J) = atomMass μ ^ J.card := by
    change (Measure.pi fun _ : U => μ) (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp only [apply_ite μ,measure_univ,← prod_filter]
    simp [atomMass]
  have mass₂ (I J : Finset U) : iidColumns μ N (E I J) = atomMass μ^(I.card*J.card) := by
    change (Measure.pi fun _ : U => ν) (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp only [apply_ite ν,measure_univ,mass₁,← prod_filter]
    simp [← pow_mul,Nat.mul_comm]
  let G (k : Finset U × Finset U) := if L ≤ k.1.card*k.2.card then E k.1 k.2 else ∅
  have hb (k : Finset U × Finset U) : iidColumns μ N (G k) ≤ atomMass μ^L := by
    by_cases hk : L ≤ k.1.card*k.2.card
    · simpa only [G,if_pos hk,mass₂] using pow_le_pow_right_of_le_one' (atomMass_le_one μ) hk
    · simp [G,hk]
  have cov : atomBlocks μ N L ⊆ ⋃ k : Finset U × Finset U, G k := by
    rintro A ⟨I,J,h,hA⟩
    refine mem_iUnion.mpr ⟨(I,J),?_⟩
    simp only [G,if_pos h]
    intro i _
    change A i ∈ (if i ∈ I then D J else Set.univ)
    by_cases hi : i ∈ I
    · rw [if_pos hi]
      intro j _
      by_cases hj : j ∈ J
      · simpa [hj] using hA i hi j hj
      · simp [hj]
    · simp [hi]
  apply (measure_mono cov).trans ((measure_iUnion_le G).trans ((ENNReal.tsum_le_tsum hb).trans_eq _))
  rw [tsum_fintype]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,U,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_pow]
  norm_num

noncomputable def nzSupport {N : ℕ} (w : Fin N → ℝ) := univ.filter fun i => w i ≠ 0

def lacksBoundedRelation (N M : ℕ) (a : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    (support q).card < (tightRows A v q).card ∧ a*N ≤ ((tightRows A v q).card:ℝ) ∧
    ¬ ∃ w : Fin N → ℝ, w ≠ 0 ∧ (nzSupport w).card ≤ M ∧
      (∀ i ∉ tightRows A v q, w i = 0) ∧ ∑ i, w i = 0 ∧ ∀ j ∈ support q, colPay A w j = 0}

/-- A macroscopic surplus vertex admits an affine dependence supported on at
most M rows, outside an exponentially rare event independent of the vertex. -/
theorem bounded_relation_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ) (ha : (atomMass μ).toReal/2 < a)
    (hd : (atomMass μ).toReal < 1) :
    ∃ M : ℕ, ∃ c > 0, ∀ n : ℕ,
      (iidColumns μ (n+1)).real (lacksBoundedRelation (n+1) M a) ≤ 3*Real.exp (-c*(n+1)) := by
  obtain ⟨δ,hδ,e,he,Hs⟩ := small_long_exponential μ sym a ha hd
  let d := (atomMass μ).toReal
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  obtain ⟨K,hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hd₀ hd).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/8)).exists
  have base : 4*d^K ≤ 1/2 := by linarith
  obtain ⟨M,hM⟩ := exists_nat_gt ((K:ℝ)/δ)
  have cap : (K:ℝ) ≤ δ*M := (mul_comm δ (M:ℝ)) ▸ ((div_lt_iff₀ hδ).mp hM).le
  let c := min e (Real.log 2)
  refine ⟨M,c,lt_min he (Real.log_pos (by norm_num)),?_⟩
  intro n
  let N := n+1
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  let L := ⌊δ*(N:ℝ)⌋₊
  have hl : (L:ℝ) ≤ δ*((n:ℝ)+1) := by simpa [N,L] using Nat.floor_le (mul_nonneg hδ.le hn)
  have cov : lacksBoundedRelation N M a ≤ᵐ[P] (smallLong N L a ∪ atomBlocks μ N (K*N) : Set _) := by
    filter_upwards [ae_surplus_relation μ n] with A hA
    rintro ⟨v,p,q,hp,hq,hgap,ht,bad⟩
    by_cases hlo : (support q).card ≤ L
    · exact Or.inl ⟨v,p,q,hp,hq,hlo,ht⟩
    · obtain ⟨w,hw,hT,hm,hJ,hcell⟩ := hA q v hq.1.1 hgap
      have hlarge : M < (nzSupport w).card := lt_of_not_ge fun h => bad ⟨w,hw,h,hT,hm,hJ⟩
      have h₀ : δ*(N:ℝ) ≤ (support q).card := (Nat.lt_floor_add_one _).le.trans
        (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hlo))
      have hgr := Nat.cast_le (α := ℝ).mpr hlarge.le
      have hmul := mul_le_mul h₀ hgr (Nat.cast_nonneg M) (Nat.cast_nonneg (support q).card)
      have hcost : (K:ℝ)*N ≤ (nzSupport w).card*((support q).card:ℝ) :=
        (mul_le_mul_of_nonneg_right cap hn).trans ((by ring : δ*M*(N:ℝ) = δ*N*M).le.trans
          (hmul.trans_eq (by ring)))
      exact Or.inr ⟨nzSupport w,support q,by exact_mod_cast hcost,fun i hi j hj =>
        hcell i (mem_filter.mp hi).2 j hj⟩
  have hh : P.real (atomBlocks μ N (K*N)) ≤ (1/2:ℝ)^N := by
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.pow_ne_top (measure_ne_top μ (atomSet μ)))) (atomBlocks_le μ N (K*N))
    apply H.trans
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow]
    change ((4:ℝ≥0∞).toReal)^N*d^(K*N) ≤ (1/2:ℝ)^N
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
  have H := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae cov)).trans
    ((measureReal_union_le (μ := P) _ _).trans
      (add_le_add (hs.trans (mul_le_mul_of_nonneg_left hs' (by norm_num))) (hh.trans hex)))
  apply H.trans_eq
  simp [N,c]
  ring

end GameUniqueness.AtomicBridge
