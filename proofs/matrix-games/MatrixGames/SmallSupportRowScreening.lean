import MatrixGames.FairSignConstraintSurplus
import MatrixGames.SmallSupportConstraintSurplus
import Mathlib.Probability.CDF
import MatrixGames.RectangularRankDefect

/-! Small supports can be screened by testing whether all their coordinates exceed
a threshold in a single row, then counting rows with any such coordinate. -/
namespace GameUniqueness.AtomicBridge
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators Topology

private def allHigh {N : ℕ} (b : ℝ) (J : Finset (Fin N)) : Set (Fin N → ℝ) :=
  Set.univ.pi (fun j => if j∈J then Ioi b else Set.univ)

private def anyHigh {N : ℕ} (b : ℝ) (J : Finset (Fin N)) : Set (Fin N → ℝ) :=
  ⋃ j ∈ J, (fun r : Fin N → ℝ => r j) ⁻¹' Ioi b

private theorem allHigh_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (b : ℝ) (J : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N => μ).real (allHigh b J) = (μ.real (Ioi b))^J.card := by
  rw [measureReal_def,allHigh,Measure.pi_pi]
  simp only [apply_ite μ,measure_univ,←Finset.prod_filter]
  simp [measureReal_def]

private theorem anyHigh_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (b : ℝ) (J : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N => μ).real (anyHigh b J) ≤ J.card*μ.real (Ioi b) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  simp only [measureReal_def,(column_marginal μ _).measure_preimage measurableSet_Ioi.nullMeasurableSet,
    sum_const,nsmul_eq_mul]
  rfl

private theorem row_le {N : ℕ} {q : Fin N → ℝ} (hq : IsStrategy q) (r : Fin N → ℝ) (b : ℝ)
    (h : r ∉ anyHigh b (support q)) : rowDot r q ≤ b := by
  rw [←mul_one b,←hq.2,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases z : q j=0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt (fun hj => h (mem_iUnion₂.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ j,lt_of_le_of_ne (hq.1 j) (Ne.symm z)⟩,hj⟩))) (hq.1 j)

private theorem row_gt {N : ℕ} {q : Fin N → ℝ} (hq : IsStrategy q) (r : Fin N → ℝ) (b : ℝ)
    (h : r ∈ allHigh b (support q)) : b < rowDot r q := by
  obtain ⟨j,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (hq.2.trans_ne one_ne_zero)
  have incr (k : Fin N) (hk : q k ≠ 0) : b*q k < r k*q k := by
    have pos := lt_of_le_of_ne (hq.1 k) (Ne.symm hk)
    have high := h k (Set.mem_univ _)
    change r k ∈ (if k∈support q then Ioi b else Set.univ) at high
    exact mul_lt_mul_of_pos_right (by simpa only [if_pos (show k∈support q from
      mem_filter.mpr ⟨mem_univ k,pos⟩),Set.mem_Ioi] using high) pos
  rw [←mul_one b,←hq.2,mul_sum]
  exact sum_lt_sum (fun k _ => by by_cases z : q k=0; simp [z]; exact (incr k z).le)
    ⟨j,mem_univ j,incr j nz⟩

/-- An upper tail of small positive mass suffices to exclude every bounded support
optimal vertex having at least a fixed positive fraction of tight rows. -/
theorem smallLong_of_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (b a : ℝ) (K : ℕ)
    (hp : 0 < μ.real (Ioi b)) (hsmall : (K:ℝ)*μ.real (Ioi b)<a) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (smallLong N K a) ≤ C*Real.exp (-c*N) := by
  classical
  let p := μ.real (Ioi b)
  let u := p^K
  have h1 : p≤1 := measureReal_le_one
  have hu : 0<u := pow_pos hp _
  obtain ⟨c,hc,tail⟩ := marked_chernoff (K*p) a (mul_nonneg (Nat.cast_nonneg _) hp.le) hsmall
  let d := min c u
  have hd : 0<d := lt_min hc hu
  obtain ⟨δ,hδ,cnt⟩ := small_entropy (d/2) (half_pos hd)
  refine ⟨d/2,half_pos hd,2,by norm_num,?_⟩
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ).eventually_ge_atTop (K:ℝ)] with N hk
  let ν := Measure.pi fun _ : Fin N => μ
  let P := iidColumns μ N
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  let S := maskBall (∅ : Finset (Fin N)) K
  let Miss (J : Finset (Fin N)) := Set.univ.pi fun _ : Fin N => (allHigh b J)ᶜ
  let Many (J : Finset (Fin N)) := {A : Fin N → Fin N → ℝ | a*N ≤ ((univ.filter (fun i => A i ∈ anyHigh b J)).card:ℝ)}
  have emp (J : Finset (Fin N)) : symmDiff J ∅ = J := symmDiff_bot J
  have sz (J : Finset (Fin N)) (hj : J∈S) : J.card≤K := by
    simpa [S,maskBall,emp] using hj
  have inc : smallLong N K a ⊆ ⋃ J ∈ S, Miss J ∪ Many J := by
    rintro A ⟨v,x,q,hx,hq,hk,ht⟩
    apply mem_iUnion₂.mpr ⟨support q,by simpa [S,maskBall,emp] using hk,?_⟩
    by_cases hm : A ∈ Miss (support q)
    · exact Or.inl hm
    obtain ⟨i,hi⟩ : ∃ i, A i ∈ allHigh b (support q) := by
      by_cases hn : ∃ i, A i ∈ allHigh b (support q)
      · exact hn
      · exact (hm (fun i _ h => hn ⟨i,h⟩)).elim
    have hv : b<v := (row_gt hq.1.1 (A i) b hi).trans_le (hq.1.2 i)
    apply Or.inr
    refine ht.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro j hj
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hh
    have e : rowDot (A j) q=v := (mem_filter.mp hj).2
    exact (not_le_of_gt hv) (e ▸ row_le hq.1.1 (A j) b hh)
  have rare (J : Finset (Fin N)) (hj : J ∈ S) : P.real (Miss J ∪ Many J) ≤ 2*Real.exp (-d*N) := by
    have allM : MeasurableSet (allHigh b J) := MeasurableSet.univ_pi fun _ => by split_ifs <;> measurability
    have anyM : MeasurableSet (anyHigh b J) := MeasurableSet.biUnion (Finset.countable_toSet J)
      (fun j _ => measurableSet_Ioi.preimage (measurable_pi_apply j))
    have m : P.real (Miss J) ≤ Real.exp (-u*N) := by
      change ((Measure.pi (fun _ : Fin N => ν)) (Set.univ.pi _)).toReal ≤ _
      rw [Measure.pi_pi,prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow]
      change (ν.real (allHigh b J)ᶜ)^N ≤ _
      rw [measureReal_compl allM,measureReal_univ_eq_one,allHigh_mass]
      rw [mul_comm,Real.exp_nat_mul]
      apply pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp.le h1))
      linarith only [pow_le_pow_of_le_one hp.le h1 (sz J hj),Real.add_one_le_exp (-u)]
    have v := tail (Fin N → ℝ) ν (anyHigh b J) anyM
      ((anyHigh_mass μ b J).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz J hj) hp.le)) (Fin N)
    have t : P.real (Many J) ≤ Real.exp (-c*N) := by simpa only [Fintype.card_fin] using v
    have r (y : ℝ) (h : d≤y) : Real.exp (-y*N) ≤ Real.exp (-d*N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
    exact (measureReal_union_le _ _).trans ((add_le_add (m.trans (r _ (min_le_right ..)))
      (t.trans (r _ (min_le_left ..)))).trans_eq (by ring))
  have bd := (measureReal_mono (μ := P) inc).trans
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum rare))
  rw [sum_const,nsmul_eq_mul] at bd
  have e := cnt N K ∅ hk
  apply bd.trans ((mul_le_mul_of_nonneg_right e (by positivity : 0≤2*Real.exp (-d*N))).trans_eq _)
  rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

private theorem tail_or_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0<ε) :
    (∃ x : ℝ, 0 < μ.real (Set.Ioi x) ∧ μ.real (Set.Ioi x)<ε) ∨
    ∃ b : ℝ, (∀ᵐ x ∂μ, x≤b) ∧ 0<μ.real {b} := by
  classical
  open ProbabilityTheory in
    let F := cdf μ
    have tail (x : ℝ) : μ.real (Set.Ioi x) = 1-F x := by
      rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,←cdf_eq_real]
    by_cases h : ∃ x : ℝ, 0<μ.real (Set.Ioi x) ∧ μ.real (Set.Ioi x)<ε
    · exact Or.inl h
    right
    let S := {x : ℝ | F x < 1}
    have gap (x : ℝ) (hx : x∈S) : F x ≤ 1-ε := by
      have hx' : F x<1 := hx
      by_contra! w
      exact h ⟨x,by rw [tail]; linarith,by rw [tail]; linarith⟩
    have non : S.Nonempty := (tendsto_cdf_atBot μ).eventually_lt_const zero_lt_one |>.exists
    obtain ⟨M,hM⟩ := (tendsto_cdf_atTop μ).eventually_const_lt
      (show 1-ε<1 by linarith) |>.exists
    have bound : BddAbove S := ⟨M,fun x hx => le_of_not_gt (fun w =>
      (not_lt_of_ge (gap x hx)) (hM.trans_le (F.mono w.le)))⟩
    let b := sSup S
    have hi (x : ℝ) (hx : b<x) : F x=1 := le_antisymm (cdf_le_one _ _)
      (le_of_not_gt (fun h => (not_le_of_gt hx) (le_csSup bound (show x∈S from h))))
    have fb : F b=1 := by
      rw [←F.iInf_Ioi_eq b]
      simp only [hi _ (Subtype.property _),ciInf_const]
    have leftB : Function.leftLim F b ≤ 1-ε := by
      apply le_of_tendsto (F.mono.tendsto_leftLim b)
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨y,hy,xy⟩ := exists_lt_of_lt_csSup non (show x<b from hx)
      exact (F.mono xy.le).trans (gap y hy)
    refine ⟨b,?_,?_⟩
    · rw [ae_iff]
      change μ {x : ℝ | ¬x≤b}=0
      simp only [not_le]
      apply (measureReal_eq_zero_iff (μ := μ) (s := Set.Ioi b)).mp
      rw [tail,fb,sub_self]
    · have atom : μ {b} = ENNReal.ofReal (F b-Function.leftLim F b) := by
        rw [←measure_cdf μ]
        exact F.measure_singleton b
      rw [measureReal_def,atom,ENNReal.toReal_ofReal (by linarith)]
      linarith

/-- A fixed support ceiling and a linear tight-set floor cost exponentially
small probability for every non-Dirac probability measure on the real line. -/
theorem general_smallLong (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (non : ∀ x : ℝ, μ.real {x}<1) (a : ℝ) (ha : 0<a) (K : ℕ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (smallLong N K a) ≤ C*Real.exp (-c*N) := by
  rcases tail_or_endpoint μ (a/((K:ℝ)+1)) (by positivity) with ⟨b,hb,hi⟩ | ⟨b,hb,hi⟩
  · apply smallLong_of_tail μ b a K hb
    have h := (lt_div_iff₀ (by positivity : 0<(K:ℝ)+1)).mp hi
    nlinarith only [h,hb]
  · obtain ⟨c,hc,C,hC,H⟩ := tinySupport_exponential μ b hb hi (non b) K
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [H] with N nH
    letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
    exact (measureReal_mono (fun _ ⟨v,p,q,hp,hq,hk,_⟩ => ⟨v,p,q,hp,hq.1,hk⟩) :
      (iidColumns μ N).real (smallLong N K a) ≤ (iidColumns μ N).real (tinySupport N K)).trans nH

end GameUniqueness.AtomicBridge
