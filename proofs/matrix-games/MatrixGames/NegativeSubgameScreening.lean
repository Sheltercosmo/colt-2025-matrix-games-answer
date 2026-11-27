import MatrixGames.AtomicScreenRecovery
import MatrixGames.NegativeRectangularValue
import MatrixGames.RectangularSignTail

/-! The columns of a screen are determined by its exposed rows. All
remaining rows therefore test a fixed rectangular subgame, even with atoms. -/
namespace GameUniqueness.AtomicBridge
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators

private def negMask {N : ℕ} (I H : Finset (Fin N)) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ q, IsStrategy q ∧ support q ⊆ H ∧ ∀ i ∉ I, rowPay A q i < 0}

private theorem open_negMask {N : ℕ} (I H : Finset (Fin N)) : IsOpen (negMask I H) := by
  have eq : negMask I H = ⋃ q, ⋃ (_ : IsStrategy q ∧ support q ⊆ H),
      ⋂ i : {i : Fin N // i ∉ I}, {A : Fin N → Fin N → ℝ | rowPay A q i.val < 0} := by
    ext A
    simp [negMask,and_assoc]
  rw [eq]
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i =>
    isOpen_lt (by unfold rowPay; fun_prop) continuous_const

private theorem screen_meas {N : ℕ} (I K H : Finset (Fin N)) :
    MeasurableSet {A | screen I K A = H} := by
  have e : {A | screen I K A = H} = ⋂ j, if j ∈ H then {A | j ∈ screen I K A} else
      {A | j ∈ screen I K A}ᶜ := by
    ext A
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h j
      split_ifs with hj <;> simpa [h]
    · intro h
      ext j
      by_cases hj : j ∈ H
      · simpa [hj] using h j
      · simpa [hj] using h j
  rw [e]
  exact MeasurableSet.iInter fun j => by split_ifs <;> first | exact screen_mem_measurable .. | exact (screen_mem_measurable ..).compl

private noncomputable def enumMask {N : ℕ} (H : Finset (Fin N)) : Fin H.card ≃ H :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
private noncomputable def labels {N : ℕ} (H : Finset (Fin N)) : Fin H.card ↪ Fin N :=
  (enumMask H).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

private theorem sum_mask {N : ℕ} (H : Finset (Fin N)) (f : Fin N → ℝ)
    (hz : ∀ j ∉ H, f j=0) : ∑ j : Fin H.card, f (labels H j) = ∑ j, f j := by
  calc
    _ = ∑ j : H, f j := Equiv.sum_comp (enumMask H) (fun j : H => f j)
    _ = ∑ j ∈ H, f j := by rw [←sum_attach H,attach_eq_univ]
    _ = _ := sum_subset (subset_univ H) (fun j _ hj => hz j hj)

private theorem rectangle_negative (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (I H : Finset (Fin N))
    (hi : 0<Iᶜ.card) (hh : 0<H.card) :
    (iidColumns μ N).real (negMask I H) ≤
      2*(∑ k ∈ range H.card,((Iᶜ.card+H.card-1).choose k:ℝ))/((2:ℝ)^Iᶜ.card*2^H.card) := by
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  let cut := fun (A : Fin N → Fin N → ℝ) (j : Fin H.card) (i : Fin Iᶜ.card) =>
    A (labels Iᶜ i) (labels H j)
  have pres : MeasurePreserving cut (iidColumns μ N) (RectangularBand.iid μ Iᶜ.card H.card) :=
    (RectangularCover.iid_select μ (labels Iᶜ) (labels H)).comp (iidColumns_transpose μ N)
  have inc : negMask I H ⊆ cut ⁻¹' (RectangularBand.boardValue hi hh ⁻¹' Iio 0) := by
    rintro A ⟨q,hq,hs,pg⟩
    have zero (j) (hj : j ∉ H) : q j=0 := le_antisymm
      (le_of_not_gt fun h => hj (hs (mem_filter.mpr ⟨mem_univ _,h⟩))) (hq.1 j)
    let y := fun j : Fin H.card => q (labels H j)
    let B := fun i j => cut A j i
    have hy : IsStrategy y := ⟨fun _ => hq.1 _,(sum_mask H q zero).trans hq.2⟩
    have neg (i : Fin Iᶜ.card) : rowPay B y i<0 := by
      have eq : rowPay B y i = rowPay A q (labels Iᶜ i) :=
        sum_mask H (fun j => A (labels Iᶜ i) j * q j) (fun j h => by simp [zero j h])
      exact eq.trans_lt (pg _ (mem_compl.mp ((enumMask Iᶜ i).property)))
    letI : Nonempty (Fin Iᶜ.card) := ⟨⟨0,hi⟩⟩
    let u := univ.sup' univ_nonempty (rowPay B y)
    have col : ColOptimalAt B u y := ⟨hy,fun i => le_sup' _ (mem_univ i)⟩
    obtain ⟨p,_,hp,_⟩ := RectangularBand.boardValue_spec hi hh (cut A)
    exact (weak_duality hp col).trans_lt ((sup'_lt_iff univ_nonempty).mpr (fun i _ => neg i))
  apply (measureReal_mono inc).trans
  rw [measureReal_def,pres.measure_preimage ((RectangularBand.measurable_boardValue hi hh)
    measurableSet_Iio).nullMeasurableSet]
  exact OptimalFaceSigns.rectangular_strict_negative μ sym hi hh

private def fixedNegative {N : ℕ} (I K : Finset (Fin N)) (h : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ((screen I K A).card:ℝ) ≤ h*N ∧ A ∈ negMask I (screen I K A)}

private theorem fixedNegative_meas {N : ℕ} (I K : Finset (Fin N)) (h : ℝ) :
    MeasurableSet (fixedNegative I K h) := by
  have eq : fixedNegative I K h = ⋃ H : Finset (Fin N), ⋃ (_ : (H.card:ℝ) ≤ h*N),
      {A | screen I K A = H} ∩ negMask I H := by
    ext A
    change (_ ∧ _) ↔ _
    simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq]
    exact ⟨fun ⟨hs,hn⟩ => ⟨_,hs,rfl,hn⟩,fun ⟨_,hs,he,hn⟩ => he ▸ ⟨hs,hn⟩⟩
  rw [eq]
  exact MeasurableSet.iUnion fun H => MeasurableSet.iUnion fun _ =>
    (screen_meas I K H).inter (open_negMask I H).measurableSet

private theorem fixed_conditional (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (I K : Finset (Fin N))
    (hi : 0<Iᶜ.card) (h d : ℝ) (hd : 0≤d)
    (htail : ∀ l : ℕ, 0<l → (l:ℝ)≤h*N →
      2*(∑ k ∈ range l,((Iᶜ.card+l-1).choose k:ℝ))/((2:ℝ)^Iᶜ.card*2^l) ≤ d) :
    (iidColumns μ N).real (fixedNegative I K h) ≤ d := by
  let U := Fin N
  let O := {i : U // i ∉ I}
  let ν := Measure.pi fun _ : U => μ
  let X := I → U → ℝ
  let Y := O → U → ℝ
  let L := Measure.pi fun _ : I => ν
  let M := Measure.pi fun _ : O => ν
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure L := ⟨by simp [L,Measure.pi_univ]⟩
  letI : IsProbabilityMeasure M := ⟨by simp [M,Measure.pi_univ]⟩
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : U => U → ℝ) (fun i => i ∈ I)
  have pres : MeasurePreserving e (iidColumns μ N) (L.prod M) := by
    dsimp only [e,L,M,ν,U,O,iidColumns]
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin N => Measure.pi fun _ : Fin N => μ) (fun i => i ∈ I) using 1
    congr 2
    apply Subsingleton.elim
  let E := fixedNegative I K h
  let D := e.symm ⁻¹' E
  have mD : MeasurableSet D := e.symm.measurable (fixedNegative_meas I K h)
  have bound (x : X) : M (Prod.mk x ⁻¹' D) ≤ ENNReal.ofReal d := by
    let H := screen I K (e.symm (x,(0:Y)))
    have fixed (y : Y) : screen I K (e.symm (x,y)) = H := by
      apply screen_eq_of_rows
      intro i hi
      exact (congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y))) ⟨i,hi⟩).trans
        (congrFun (congrArg Prod.fst (e.apply_symm_apply (x,(0:Y)))) ⟨i,hi⟩).symm
    let r := fun (A : U → U → ℝ) (i : O) => A i
    have pr : MeasurePreserving r (iidColumns μ N) M :=
      TieRates.iid_restrict ν (⟨Subtype.val,Subtype.val_injective⟩ : O ↪ U)
    have hs : MeasurableSet (Prod.mk x ⁻¹' D) := mD.preimage (measurable_const.prodMk measurable_id)
    rw [←pr.measure_preimage hs.nullMeasurableSet]
    have incl : r ⁻¹' (Prod.mk x ⁻¹' D) ⊆ negMask I H := by
      rintro A ⟨_,q,hq,cs,ws⟩
      rw [fixed] at cs
      refine ⟨q,hq,cs,?_⟩
      intro i hi
      have eg := congrFun (congrArg Prod.snd (e.apply_symm_apply (x,r A))) ⟨i,hi⟩
      change (e.symm (x,r A)) i = A i at eg
      simpa only [rowPay,eg] using ws i hi
    by_cases non : (r ⁻¹' (Prod.mk x ⁻¹' D)).Nonempty
    · obtain ⟨A,hA⟩ := non
      have sz : (H.card:ℝ) ≤ h*N := by
        have eq := fixed (r A)
        exact eq ▸ hA.1
      obtain ⟨q,hq,supp,_⟩ := incl hA
      have pos : 0<H.card := card_pos.mpr (by
        obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (hq.2.trans_ne one_ne_zero)
        exact ⟨j,supp (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hq.1 j) hj.symm⟩)⟩)
      apply (measure_mono incl).trans
      apply (ENNReal.le_ofReal_iff_toReal_le (by dsimp [iidColumns]; finiteness) hd).mpr
      exact (rectangle_negative μ sym I H hi pos).trans (htail _ pos sz)
    · simp [Set.not_nonempty_iff_eq_empty.mp non]
  have he : e ⁻¹' D = E := by ext A; simp [D]
  change ((iidColumns μ N) E).toReal ≤ d
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mp
  rw [←he,pres.measure_preimage mD.nullMeasurableSet,Measure.prod_apply mD]
  exact (lintegral_mono bound).trans (by rw [lintegral_const,measure_univ,mul_one])

def negativeScreens (N M : ℕ) (h : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ I K : Finset (Fin N), I.card ≤ M ∧ K.card ≤ M ∧ ((screen I K A).card:ℝ) ≤ h*N ∧
    ∃ q, IsStrategy q ∧ support q ⊆ screen I K A ∧ ∀ i, rowPay A q i < 0}

/-- A fixed finite number of seed rows and columns can screen a strictly
winning column mix into at most hN allowed columns only with exponentially
small probability. The rectangular bound is conditional on the actual
random mask; summing over all its possible outcomes costs no factor. -/
theorem negativeScreens_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h : ℝ) (hh : 0≤h) (h1 : h<1) (M : ℕ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ,
      (iidColumns μ N).real (negativeScreens N M h) ≤ C*Real.exp (-c*N) := by
  obtain ⟨c,hc,C,hC,tail⟩ := RectangularSignTail.exponential h hh h1 M
  obtain ⟨δ,hδ,num⟩ := small_entropy (c/4) (by positivity)
  obtain ⟨R,hR⟩ := exists_nat_gt ((M:ℝ)/δ)
  let Q := max R (M+1)
  let B := max C (Real.exp ((c/2)*Q))
  refine ⟨c/2,by positivity,B,hC.trans_le (le_max_left _ _),?_⟩
  intro N
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  by_cases hn : Q ≤ N
  · have hm : M < N := (le_max_right R (M+1)).trans hn
    have size : (M:ℝ) ≤ δ*N := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp (hR.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))
    let S := maskBall (∅ : Finset (Fin N)) M
    let E := fun z : Finset (Fin N) × Finset (Fin N) => fixedNegative z.1 z.2 h
    have emp (J : Finset (Fin N)) : symmDiff J ∅ = J := symmDiff_bot J
    have incl : negativeScreens N M h ⊆ ⋃ z ∈ S ×ˢ S,E z := by
      rintro A ⟨I,K,hI,hK,hs,q,hq,supp,neg⟩
      exact mem_iUnion₂.mpr ⟨(I,K),mem_product.mpr ⟨by simpa [S,maskBall,emp] using hI,
        by simpa [S,maskBall,emp] using hK⟩,hs,q,hq,supp,fun i _ => neg i⟩
    have bound (z : Finset (Fin N) × Finset (Fin N)) (hz : z ∈ S ×ˢ S) :
        P.real (E z) ≤ C*Real.exp (-c*N) := by
      have small : z.1.card ≤ M := by simpa [S,maskBall,emp] using (mem_product.mp hz).1
      have comp : z.1ᶜ.card = N-z.1.card := by rw [card_compl,Fintype.card_fin]
      have pos : 0<z.1ᶜ.card := by rw [comp]; omega
      exact fixed_conditional μ sym z.1 z.2 pos h _ (by positivity)
        (fun l hl hsize => tail N z.1ᶜ.card l pos hl (by rw [comp]; omega) hsize)
    have un := (measureReal_mono (μ := P) incl).trans
      ((measureReal_biUnion_finset_le (μ := P) _ _).trans (sum_le_sum bound))
    rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul] at un
    have s : (S.card:ℝ) ≤ Real.exp ((c/4)*N) := num _ _ _ size
    have count := mul_le_mul_of_nonneg_right (mul_le_mul s s (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (show 0≤C*Real.exp (-c*N) by positivity)
    apply (un.trans count).trans
    calc
      _ = C*(Real.exp ((c/4)*N)*Real.exp ((c/4)*N)*Real.exp (-c*N)) := by ring
      _ = C*Real.exp (-(c/2)*N) := by rw [←Real.exp_add,←Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · apply (measureReal_le_one (μ := P)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right C _) (Real.exp_pos _).le)
    rw [←Real.exp_add,Real.one_le_exp_iff]
    have hn' := Nat.cast_le (α := ℝ).mpr (Nat.le_of_not_ge hn)
    nlinarith [mul_le_mul_of_nonneg_left hn' hc.le]

end GameUniqueness.AtomicBridge
