import MatrixGames.PositiveSubgameMasks

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge
open OptimalFaceSigns

theorem capacity_weighted (n d : ℕ) : (capacity n d:ℝ) ≤ 2^d*(3/2:ℝ)^n := by
  have step (n d : ℕ) : capacity (n+1) (d+1) = capacity n (d+1)+capacity n d := by
    unfold capacity
    have a := Finset.sum_range_succ' (fun k => (n+1).choose k) (d+1)
    have b := Finset.sum_range_succ' (fun k => n.choose k) (d+1)
    simp only [Nat.choose_succ_succ,Finset.sum_add_distrib,Nat.choose_zero_right,Nat.succ_eq_add_one] at a b
    omega
  induction n generalizing d with
  | zero =>
    have e : capacity 0 d = 1 := by
      simp [capacity,Finset.sum_range_succ',Nat.choose_zero_succ]
    rw [e]
    simpa using (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : 1≤(2:ℝ)^d)
  | succ n ih =>
    cases d with
    | zero => simpa [capacity] using (one_le_pow₀ (by norm_num : (1:ℝ)≤3/2) : 1≤(3/2:ℝ)^(n+1))
    | succ d =>
      rw [step,Nat.cast_add]
      exact (add_le_add (ih (d+1)) (ih d)).trans_eq (by ring)

def screenedPositive {N : ℕ} (I K : Finset (Fin N)) (G : ℕ) (h : ℝ) :
    Set (Fin N → Fin N → ℝ) := {A | ((screen I K A).card:ℝ) ≤ h*N ∧ A∈positiveInside (screen I K A) G}

theorem fixed_positive_screen (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} [NeZero N]
    (I K : Finset (Fin N)) (G : ℕ) (h : ℝ) :
    (iidColumns μ N).real (screenedPositive I K G h) ≤
        2^(G+1)*Real.exp (-(Real.log (4/3)*(1-h))*N) := by
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure (fun _ : Fin N => Measure.pi fun _ : Fin N => μ)
  let Z (H : Finset (Fin N)) := if (H.card:ℝ)≤h*N then positiveInside H G ∩ screenMask I K H else ∅
  let r := (2:ℝ)^(G+1)*Real.exp (-(Real.log (4/3)*(1-h))*N)
  have sub : screenedPositive I K G h ⊆ ⋃ H, Z H := by
    rintro A ⟨hs,hv⟩
    exact mem_iUnion.mpr ⟨screen I K A,by simpa [Z,hs,screenMask] using hv⟩
  have each (H : Finset (Fin N)) : P.real (Z H) ≤ r*P.real (screenMask I K H) := by
    dsimp only [Z]
    split
    next hh =>
      let L := N-H.card
      have bd := positive_mask_bound μ sym I K H G
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (measure_ne_top _ _)) bd
      simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at hr
      change (2:ℝ)^L*P.real (positiveInside H G ∩ screenMask I K H) ≤
        (capacity L (G+1):ℝ)*P.real (screenMask I K H) at hr
      have hw := (hr.trans (mul_le_mul_of_nonneg_right (capacity_weighted L (G+1)) measureReal_nonneg))
      have hx : P.real (positiveInside H G ∩ screenMask I K H) ≤
          ((2:ℝ)^(G+1)*(3/4:ℝ)^L)*P.real (screenMask I K H) := by
        apply le_of_mul_le_mul_left (a := (2:ℝ)^L) _ (by positivity)
        apply hw.trans_eq
        rw [show (3/2:ℝ)^L = 2^L*(3/4:ℝ)^L by rw [←mul_pow]; norm_num]
        ring
      apply hx.trans (mul_le_mul_of_nonneg_right _ measureReal_nonneg)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show (3/4:ℝ)=Real.exp (-Real.log (4/3)) by
        rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,←Real.exp_nat_mul,Real.exp_le_exp]
      have hL : (L:ℝ)=(N:ℝ)-H.card := Nat.cast_sub (by simpa using card_le_univ H)
      rw [hL]
      nlinarith [mul_le_mul_of_nonneg_right hh (Real.log_pos (by norm_num : (1:ℝ)<4/3)).le]
    next =>
      rw [measureReal_empty]
      dsimp [r]
      positivity
  have hpart : Pairwise (Function.onFun Disjoint (screenMask I K)) := by
    intro H J h
    exact Set.disjoint_left.mpr fun A h₁ h₂ => h ((Eq.symm h₁).trans h₂)
  have sumw : (∑ H, P.real (screenMask I K H))=1 := by
    rw [←measureReal_iUnion_fintype hpart (screenMask_measurable I K)]
    have u : (⋃ H, screenMask I K H) = Set.univ := by
      exact Set.eq_univ_of_forall (fun A => mem_iUnion.mpr ⟨_,rfl⟩)
    simp [u]
  exact ((measureReal_mono (μ := P) sub).trans
    ((measureReal_iUnion_fintype_le _).trans (sum_le_sum fun H _ => each H))).trans_eq
      (by rw [←mul_sum,sumw,mul_one])

def screenedPositiveSeeds (N M G : ℕ) (h : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ I K : Finset (Fin N), I.card ≤ M ∧ K.card ≤ M ∧ A ∈ screenedPositive I K G h}

theorem screened_positive_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (M G : ℕ) (h : ℝ) (hh : h < 1) :
    ∃ c>0, ∃ C>0, ∀ n : ℕ, (iidColumns μ (n+1)).real (screenedPositiveSeeds (n+1) M G h) ≤
      C*Real.exp (-c*(n+1)) := by
  let e := Real.log (4/3)*(1-h)
  have he : 0<e := mul_pos (Real.log_pos (by norm_num)) (sub_pos.mpr hh)
  obtain ⟨δ,hδ,Hδ⟩ := small_entropy (e/4) (by positivity)
  obtain ⟨T,hT⟩ := exists_nat_gt ((M:ℝ)/δ)
  let D := (2:ℝ)^(G+1)
  have hD : 1≤D := one_le_pow₀ (by norm_num)
  refine ⟨e/2,by positivity,D*Real.exp ((e/2)*T),by positivity,?_⟩
  intro n
  let N := n+1
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure (fun _ : Fin N => Measure.pi fun _ : Fin N => μ)
  change P.real _ ≤ D*Real.exp ((e/2)*T)*Real.exp (-(e/2)*((n:ℝ)+1))
  rw [←Nat.cast_one (R := ℝ),←Nat.cast_add]
  change P.real _ ≤ D*Real.exp ((e/2)*T)*Real.exp (-(e/2)*(N:ℝ))
  by_cases hn : N < T
  · apply (measureReal_le_one (μ := P)).trans
    rw [mul_assoc,←Real.exp_add]
    have one : 1≤Real.exp ((e/2)*T+-(e/2)*N) := (Real.one_le_exp_iff.mpr (by
      have hc := Nat.cast_le (α := ℝ).mpr hn.le
      nlinarith [mul_le_mul_of_nonneg_left hc he.le]))
    simpa using mul_le_mul hD one (by norm_num : (0:ℝ)≤1) (by linarith : 0≤D)
  have cut : (M:ℝ) ≤ δ*N := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hT.le.trans (Nat.cast_le.mpr (Nat.le_of_not_gt hn)))
  let B := maskBall (∅ : Finset (Fin N)) M
  have hb : (B.card:ℝ) ≤ Real.exp ((e/4)*N) := Hδ N M ∅ cut
  have emp (I : Finset (Fin N)) : symmDiff I ∅ = I := symmDiff_bot I
  have sub : screenedPositiveSeeds N M G h ⊆
      ⋃ z ∈ B ×ˢ B, screenedPositive z.1 z.2 G h := by
    rintro A ⟨I,K,hI,hK,hw⟩
    exact mem_iUnion₂.mpr ⟨(I,K),mem_product.mpr ⟨by simpa [B,maskBall,emp] using hI,
      by simpa [B,maskBall,emp] using hK⟩,hw⟩
  have est (z : Finset (Fin N) × Finset (Fin N)) (_ : z∈B ×ˢ B) :
      P.real (screenedPositive z.1 z.2 G h) ≤ D*Real.exp (-e*N) :=
    fixed_positive_screen μ sym z.1 z.2 G h
  have HH := (measureReal_mono (μ := P) sub).trans
    ((measureReal_biUnion_finset_le (μ := P) _ _).trans (sum_le_sum est))
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul] at HH
  apply HH.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hb hb (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (show 0≤D*Real.exp (-e*N) by positivity)).trans
  rw [show Real.exp ((e/4)*N)*Real.exp ((e/4)*N)*(D*Real.exp (-e*N)) =
      D*(Real.exp ((e/4)*N)*Real.exp ((e/4)*N)*Real.exp (-e*N)) by ring,
    ←Real.exp_add,←Real.exp_add,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by linarith)
  nlinarith [mul_nonneg he.le (Nat.cast_nonneg T : 0≤(T:ℝ))]

def positiveLong (N : ℕ) (a : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, 0 < v ∧ RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    (support q).card < (tightRows A v q).card ∧ a*N ≤ ((tightRows A v q).card:ℝ)}

/-- Every symmetric law with positive diffuse mass has an exponentially small
probability of a positive-value surplus vertex with more than half the
atomic mass fraction of tight rows. -/
theorem positive_long_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ)
    (ha : (atomMass μ).toReal/2 < a) (hd : (atomMass μ).toReal < 1) :
    ∃ c>0, ∃ C>0, ∀ n:ℕ, (iidColumns μ (n+1)).real (positiveLong (n+1) a) ≤
      C*Real.exp (-c*(n+1)) := by
  obtain ⟨M,h,_,hh,e,he,D,hD,HE⟩ := missingScreen_exponential μ sym a ha hd
  obtain ⟨G,f,hf,HF⟩ := large_gap_exponential μ sym a ha hd
  obtain ⟨g,hg,E,hE,HG⟩ := screened_positive_exponential μ sym M G h hh
  let c := min e (min f g)
  refine ⟨c,lt_min he (lt_min hf hg),D+3+E,by linarith,?_⟩
  intro n
  let N := n+1
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure (fun _ : Fin N => Measure.pi fun _ : Fin N => μ)
  have sub : positiveLong N a ⊆ (missingScreen N M a h ∪ largeGap N G a) ∪
      screenedPositiveSeeds N M G h := by
    rintro A ⟨v,p,q,hv,hp,hq,hs,ht⟩
    by_cases s : hasScreen M h A v q
    · obtain ⟨I,K,_,_,hi,hk,_,hu,wh⟩ := s
      by_cases z : (support q).card+G < (tightRows A v q).card
      · exact Or.inl (Or.inr ⟨v,p,q,hp,hq,z,ht⟩)
      · exact Or.inr ⟨I,K,hi,hk,wh,v,p,q,hv,hp,hq,hu,by omega⟩
    · exact Or.inl (Or.inl ⟨v,p,q,hp,hq,hs,ht,s⟩)
  have bd := (measureReal_mono (μ := P) sub).trans ((measureReal_union_le (μ := P) _ _).trans
    (add_le_add_right (measureReal_union_le (μ := P) _ _) _))
  apply bd.trans
  have cap (z : ℝ) (hz : c≤z) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hz) (show 0≤(n:ℝ)+1 by positivity))
  have t₁ := (HE n).trans (mul_le_mul_of_nonneg_left (cap e (min_le_left _ _)) hD.le)
  have t₂ := (HF n).trans (mul_le_mul_of_nonneg_left (cap f ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num))
  have t₃ := (HG n).trans (mul_le_mul_of_nonneg_left (cap g ((min_le_right _ _).trans (min_le_right _ _))) hE.le)
  exact (add_le_add (add_le_add t₁ t₂) t₃).trans_eq (by ring)

end GameUniqueness.AtomicBridge
