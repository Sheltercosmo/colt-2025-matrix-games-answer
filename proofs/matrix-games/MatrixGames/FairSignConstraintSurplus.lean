import MatrixGames.DiscreteConstraintSurplus
import MatrixGames.SymmetricEndpointMoments

/-! On the fair-sign board all optimal vertices with a linear number of
binding constraints have at most O(N/log N) more ties than support points. -/
namespace GameUniqueness.AtomicBridge
open Set Filter MeasureTheory Finset
open scoped Classical ENNReal BigOperators Topology

def tinySupport (N K : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ ColOptimalAt A v q ∧ (support q).card≤K}

private def block {N : ℕ} (b : ℝ) (J : Finset (Fin N)) : Set (Fin N → ℝ) :=
  Set.univ.pi (fun j => if j ∈ J then {b} else Set.univ)
private theorem block_meas {N : ℕ} (b : ℝ) (J : Finset (Fin N)) : MeasurableSet (block b J) :=
  MeasurableSet.univ_pi fun _ => by split_ifs <;> measurability
private theorem block_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (b : ℝ) (J : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N => μ).real (block b J) = (μ.real {b})^J.card := by
  rw [measureReal_def,block,Measure.pi_pi]
  simp only [apply_ite μ,measure_univ,←Finset.prod_filter]
  simp [measureReal_def]

/-- For any law with a nontrivial atom at its upper endpoint, a bounded
support optimal column strategy has exponentially small probability.
No symmetry or moment assumptions are needed. -/
theorem tinySupport_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ)
    (hb : ∀ᵐ x ∂μ, x≤b) (hp : 0<μ.real {b}) (hp' : μ.real {b}<1) (K : ℕ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (tinySupport N K) ≤ C*Real.exp (-c*N) := by
  let p := μ.real {b}
  let u := p^K
  have hu : 0<u := pow_pos hp _
  let e := 1-p
  have he : 0<e := sub_pos.mpr hp'
  obtain ⟨δ,hδ,cnt⟩ := small_entropy (u/2) (half_pos hu)
  refine ⟨min (e/2) (u/2),lt_min (half_pos he) (half_pos hu),2/e+1,by positivity,?_⟩
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ).eventually_ge_atTop (K:ℝ)]
    with N hk
  let ν := Measure.pi fun _ : Fin N => μ
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  letI : IsProbabilityMeasure ν := ⟨by simp [ν,Measure.pi_univ]⟩
  let S := maskBall (∅ : Finset (Fin N)) K
  let row := fun i : Fin N => {A : Fin N → Fin N → ℝ | A i ∈ block b univ}
  let miss := fun J : Finset (Fin N) => Set.univ.pi fun _ : Fin N => (block b J)ᶜ
  have bounded : ∀ᵐ A ∂P, ∀ i j, A i j ≤ b := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => ν) (i := i))
      ((Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => μ) (i := j)) hb)
  have inc : tinySupport N K ≤ᵐ[P] ((⋃ i, row i) ∪ (⋃ J ∈ S, miss J) : Set _) := by
    filter_upwards [bounded] with A hA
    rintro ⟨v,x,q,hx,hq,sz⟩
    let J := support q
    by_cases bad : A ∈ miss J
    · have emp : symmDiff J (∅ : Finset (Fin N)) = J := symmDiff_bot J
      exact Or.inr (mem_iUnion₂.mpr ⟨J,by simpa [S,maskBall,emp,J] using sz,bad⟩)
    · obtain ⟨i,hi⟩ : ∃ i, A i ∈ block b J := by
        by_contra hn
        exact bad (fun i _ h => hn ⟨i,h⟩)
      have vs : b≤v := by
        have eq : rowPay A q i = ∑ j, b*q j := by
          apply sum_congr rfl
          intro j _
          by_cases hj : j ∈ J
          · have h := hi j (Set.mem_univ _)
            change A i j ∈ (if j∈J then ({b}:Set ℝ) else Set.univ) at h
            simp [hj] at h
            rw [h]
          · have z := le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) (hq.1.1 j)
            rw [z,mul_zero,mul_zero]
        rw [←mul_sum,hq.1.2,mul_one] at eq
        exact eq ▸ hq.2 i
      obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne one_ne_zero)
      apply Or.inl (mem_iUnion.mpr ⟨i,?_⟩)
      intro j _
      have eq : A i j=b := by
        have bd := single_le_sum (s := univ) (f := fun r => x r*(b-A r j))
          (fun r _ => mul_nonneg (hx.1.1 r) (sub_nonneg.mpr (hA r j))) (mem_univ i)
        have le : (∑ r, x r*(b-A r j)) ≤ 0 := by
          simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hx.1.2,one_mul]
          exact sub_nonpos.mpr (vs.trans (hx.2 j))
        have t := (mul_eq_zero.mp (le_antisymm (bd.trans le)
          (mul_nonneg (hx.1.1 i) (sub_nonneg.mpr (hA i j))))).resolve_left nz
        exact (sub_eq_zero.mp t).symm
      simp [eq]
  have probRow (i : Fin N) : P.real (row i) = p^N := by
    have eq : row i = Set.univ.pi (fun j : Fin N => if j=i then block b univ else Set.univ) := by
      ext A
      constructor
      · intro h j _; by_cases e : j=i <;> simp_all [row]
      · intro h; simpa [row] using h i (Set.mem_univ _)
    rw [eq,measureReal_def]
    change ((Measure.pi (fun _ : Fin N => ν)) (Set.univ.pi _)).toReal = _
    rw [Measure.pi_pi]
    simp only [apply_ite ν,measure_univ,prod_ite_eq',Finset.mem_univ,if_true]
    simpa [ν,p] using block_mass μ b (univ : Finset (Fin N))
  have probMiss (J : Finset (Fin N)) (hj : J ∈ S) : P.real (miss J) ≤ Real.exp (-u*N) := by
    have sz : J.card ≤ K := by simpa [S,maskBall,show symmDiff J (∅ : Finset (Fin N))=J from symmDiff_bot J] using hj
    have mt : (1-p^J.card) ≤ Real.exp (-u) := by
      have h := pow_le_pow_of_le_one hp.le hp'.le sz
      linarith [Real.add_one_le_exp (-u)]
    change ((Measure.pi (fun _ : Fin N => ν)) (Set.univ.pi _)).toReal ≤ _
    rw [Measure.pi_pi,prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    change (ν.real (block b J)ᶜ)^N ≤ _
    rw [measureReal_compl (block_meas b J),measureReal_univ_eq_one,block_mass]
    rw [show -u*(N:ℝ)=(N:ℝ)*(-u) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp.le hp'.le)) mt N
  have hit := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae inc)).trans (measureReal_union_le _ _)
  have r := measureReal_iUnion_fintype_le (μ := P) row
  have m := (measureReal_biUnion_finset_le (μ := P) S miss).trans (sum_le_sum probMiss)
  simp only [probRow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  simp only [sum_const,nsmul_eq_mul] at m
  have psmall : p^N ≤ Real.exp (-e*N) := by
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ hp.le
    dsimp [e]; linarith [Real.add_one_le_exp (-(1-p))]
  have rm := ((mul_le_mul_of_nonneg_left psmall (Nat.cast_nonneg N)).trans (linear_mul_exp_le N e he))
  have mm := mul_le_mul_of_nonneg_right (cnt N K ∅ hk) (Real.exp_pos (-u*N)).le
  rw [←Real.exp_add,show u/2*N+ -u*N=-(u/2)*(N:ℝ) by ring] at mm
  have rate (v : ℝ) (hv : min (e/2) (u/2) ≤ v) : Real.exp (-v*N) ≤ Real.exp (-(min (e/2) (u/2))*N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) (Nat.cast_nonneg N))
  apply (hit.trans (add_le_add (r.trans (rm.trans (mul_le_mul_of_nonneg_left
    (rate _ (min_le_left ..)) (by positivity)))) (m.trans (mm.trans (rate _ (min_le_right ..)))))).trans_eq
  ring

def longDiscreteGap (N : ℕ) (a g : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    a*N≤((tightRows A v q).card:ℝ) ∧ g≤(((tightRows A v q).card-(support q).card:ℕ):ℝ)}

/-- Every linear-size tight set of an optimal column vertex, including
ones with very small support, is covered. This applies to symmetric
discrete finite alphabets avoiding zero, as well as further endpoint laws. -/
theorem longGap_log_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h0 : μ {0}=0) (b : ℝ)
    (hb : ∀ᵐ x ∂μ, x≤b) (hp : 0<μ.real {b}) (hp' : μ.real {b}<1) (a : ℝ) (ha : 0<a) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (longDiscreteGap N a (4*(Real.log 8+1)*N/Real.log N)) ≤ C*Real.exp (-c*N) := by
  obtain ⟨K,middle⟩ := medium_support μ sym h0 a ha
  obtain ⟨c,hc,C,hC,small⟩ := tinySupport_exponential μ b hb hp hp' K
  refine ⟨min c 1,lt_min hc zero_lt_one,C+2,by positivity,?_⟩
  filter_upwards [small,denseGap_log μ sym h0 (a/2) (half_pos ha),eventually_ge_atTop 1] with N hs hd hn
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  let g := 4*(Real.log 8+1)*N/Real.log N
  have sub : longDiscreteGap N a g ⊆ tinySupport N K ∪ denseGap N ((K:ℝ)/N) (a*N/2) ∪ denseGap N (a/2) g := by
    rintro A ⟨v,p,q,hp,hq,ht,hg⟩
    by_cases sm : (support q).card ≤ K
    · exact Or.inl (Or.inl ⟨v,p,q,hp,hq.1,sm⟩)
    by_cases big : (a/2)*(N:ℝ) ≤ ((support q).card:ℝ)
    · exact Or.inr ⟨v,p,q,hp,hq,big,hg⟩
    refine Or.inl (Or.inr ⟨v,p,q,hp,hq,?_,?_⟩)
    · rw [div_mul_cancel₀ _ (by positivity : (N:ℝ)≠0)]
      exact_mod_cast (Nat.le_of_not_ge sm)
    · have sz : (support q).card ≤ (tightRows A v q).card := by
        exact_mod_cast (show ((support q).card:ℝ) ≤ ((tightRows A v q).card:ℝ) by
          linarith [mul_nonneg ha.le (Nat.cast_nonneg N)])
      rw [Nat.cast_sub sz]
      linarith
  have prob := (measureReal_mono (μ := P) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  have one : Real.exp (-(N:ℝ)) ≤ Real.exp (-(min c 1)*N) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right (min_le_right c 1) (Nat.cast_nonneg N)]
  have early : Real.exp (-c*N) ≤ Real.exp (-(min c 1)*N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))
  apply (prob.trans (add_le_add (add_le_add (hs.trans (mul_le_mul_of_nonneg_left early hC.le))
    ((middle N hn).trans one)) (hd.trans one))).trans_eq
  ring

/-- Explicit fair ±1 iid board, both signs of the game value included. -/
theorem fairSigns_longGap (a : ℝ) (ha : 0<a) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns SymmetricEndpoint.fairSigns N).real (longDiscreteGap N a
        (4*(Real.log 8+1)*N/Real.log N)) ≤ C*Real.exp (-c*N) := by
  open SymmetricEndpoint in
    have hsingle : fairSigns {(1:ℝ)} = (2:ℝ≥0∞)⁻¹ := by
      norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
    have zero : fairSigns {(0:ℝ)}=0 := by
      norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
    have bounded : ∀ᵐ x ∂fairSigns, x≤1 := by
      rw [ae_iff]
      change fairSigns {x : ℝ | ¬ x ≤ 1} = 0
      have eq : {x : ℝ | ¬ x≤1}=Set.Ioi 1 := by ext; simp
      rw [eq]
      norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioi,Set.mem_Ioi]
    have mass : fairSigns.real {(1:ℝ)} = 1/2 := by rw [measureReal_def,hsingle]; norm_num
    exact longGap_log_endpoint fairSigns fairSigns_symmetric zero 1 bounded
      (by rw [mass]; norm_num) (by rw [mass]; norm_num) a ha

end GameUniqueness.AtomicBridge
