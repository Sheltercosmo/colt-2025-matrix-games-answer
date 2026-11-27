import MatrixGames.ConvexHullBandLaw

/-! Sublevel probabilities and the distance of a convex hull after independent
row retention, for arbitrary finite, nonempty rectangular real boards. -/

namespace GameUniqueness.RectangularBand
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal Classical
open BandLaw (choices constraint count_formula preserve_coordinates)

/-- A board with r rows and c columns, stored by columns. -/
abbrev Board (r c : ℕ) := Fin c → Fin r → ℝ

noncomputable def iid (μ : Measure ℝ) (r c : ℕ) : Measure (Board r c) :=
  Measure.pi fun _ : Fin c => Measure.pi fun _ : Fin r => μ

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (r c : ℕ) :
    IsProbabilityMeasure (iid μ r c) := by unfold iid; infer_instance

noncomputable def boardValue {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (b : Board r c) : ℝ := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  exact Classical.choose (exists_saddle (fun i j => b j i))

theorem boardValue_spec {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (b : Board r c) :
    ∃ p q, RowOptimalAt (fun i j => b j i) (boardValue hr hc b) p ∧
      ColOptimalAt (fun i j => b j i) (boardValue hr hc b) q := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  exact Classical.choose_spec (exists_saddle (fun i j => b j i))

@[simp] theorem boardValue_square {n : ℕ} (hn : 0 < n) (b : Board n n) :
    boardValue hn hn b = GameUniqueness.boardValue hn b := rfl

theorem measurable_boardValue {r c : ℕ} (hr : 0 < r) (hc : 0 < c) :
    Measurable (boardValue hr hc) := by
  classical
  apply measurable_of_Ioi
  intro t
  let U := fun p : Fin r → ℝ =>
    ⋂ j : Fin c, {b : Board r c | t < colPay (fun i j => b j i) p j}
  have hU (p : Fin r → ℝ) : IsOpen (U p) := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt continuous_const
    dsimp [colPay]
    fun_prop
  have he : (boardValue hr hc) ⁻¹' Ioi t = ⋃ (p : Fin r → ℝ) (_ : IsStrategy p), U p := by
    ext b
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec hr hc b
    simpa [U, guaranteesAbove] using (guaranteesAbove_iff (t := t) hp hq).symm
  rw [he]
  exact (isOpen_iUnion fun p => isOpen_iUnion fun _ => hU p).measurableSet

def flip {r c : ℕ} (s : Fin r → Bool) (b : Board r c) : Board r c :=
  fun j i => if s i then b j i else -b j i

def bandEvent {r c : ℕ} (s : Fin r → Bool) (t : ℝ) : Set (Board r c) :=
  {b | ∃ q, IsStrategy q ∧ ∀ i, s i = false → |∑ j, b j i * q j| ≤ t}

private def forms {r c : ℕ} (b : Board r c) (i : Fin r) : (Fin c → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (Matrix.mulVecLin (fun i j => b j i))

private theorem flip_feasible {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (b : Board r c) (t : ℝ) :
    boardValue hr hc b ≤ t ↔ ∃ q, IsStrategy q ∧ ∀ i, rowPay (fun i j => b j i) q i ≤ t := by
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hr hc b
  constructor
  · exact fun ht => ⟨q,hq.1,fun i => (hq.2 i).trans ht⟩
  · rintro ⟨z,hz,hz'⟩
    exact weak_duality hp ⟨hz,hz'⟩

theorem count_boards {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (b : Board r c) {t : ℝ} (ht : 0 ≤ t) :
    (∑ s : Fin r → Bool, (if boardValue hr hc (flip s b) ≤ t then 1 else 0 : ℕ)) =
      ∑ s : Fin r → Bool, (if b ∈ bandEvent s t then 1 else 0 : ℕ) := by
  classical
  let C := stdSimplex ℝ (Fin c)
  have hsign (s : Fin r → Bool) :
      (choices false t (forms b) C s).Nonempty ↔ boardValue hr hc (flip s b) ≤ t := by
    rw [flip_feasible]
    apply exists_congr
    intro q
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    have ef : forms b i q = ∑ j, b j i * q j := rfl
    cases e : s i <;> simp [constraint, Bands.lower, Bands.upper, flip, rowPay,
      e, ef, neg_mul, Finset.sum_neg_distrib]
    constructor <;> (intro h; linarith)
  have hband (s : Fin r → Bool) :
      (choices true t (forms b) C s).Nonempty ↔ b ∈ bandEvent s t := by
    apply exists_congr
    intro q
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    have ef : forms b i q = ∑ j, b j i * q j := rfl
    cases e : s i <;> simp [constraint, Bands.strip, Bands.lower, Bands.upper,
      e, ef, abs_le, and_comm]
  have he := Bands.signCount_eq_bandCount ht (List.ofFn (forms b)) C (convex_stdSimplex ..)
  have h₁ := count_formula t (forms b) C false
  have h₂ := count_formula t (forms b) C true
  simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂
  simpa only [Bands.hit, hsign, hband] using h₁.trans (he.trans h₂.symm)

theorem bandEvent_closed {r c : ℕ} (s : Fin r → Bool) (t : ℝ) :
    IsClosed (bandEvent (c := c) s t) := by
  let Q := ↥(stdSimplex ℝ (Fin c))
  let W : Set (Board r c × Q) :=
    ⋂ i : Fin r, ⋂ (_ : s i = false), {z | |∑ j, z.1 j i * (z.2.1 j)| ≤ t}
  have hclosed : IsClosed W := by
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    apply continuous_abs.comp
    apply continuous_finset_sum
    intro j _
    have h₁ : Continuous (fun z : Board r c × Q => z.1 j i) := by
      exact (continuous_apply i : Continuous (fun x : Fin r → ℝ => x i)).comp
        ((continuous_apply j : Continuous (fun x : Fin c → Fin r → ℝ => x j)).comp continuous_fst)
    have h₂ : Continuous (fun z : Board r c × Q => z.2.1 j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    exact h₁.mul h₂
  have he : Prod.fst '' W = bandEvent s t := by
    ext b
    constructor
    · rintro ⟨⟨_,q⟩,hw,rfl⟩
      exact ⟨q.1, q.2, fun i hi => mem_iInter.mp (mem_iInter.mp hw i) hi⟩
    · rintro ⟨q,hq,h⟩
      refine ⟨(b, ⟨q,hq⟩), ?_, rfl⟩
      exact mem_iInter.mpr (fun i => mem_iInter.mpr (fun hi => h i hi))
  rw [← he]
  exact isClosedMap_fst_of_compactSpace W hclosed

/-- Uniform average over all 2^r independent row masks, in unnormalized form. -/
theorem band_law_of_invariance {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (ν : Measure (Board r c))
    (hinv : ∀ s : Fin r → Bool, MeasurePreserving (flip s) ν ν) {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ≥0∞) ^ r * ν ((boardValue hr hc) ⁻¹' Iic t) = ∑ s : Fin r → Bool, ν (bandEvent s t) := by
  classical
  let D := (boardValue hr hc) ⁻¹' Iic t
  let L := fun s : Fin r → Bool => (flip s) ⁻¹' D
  let K := fun s : Fin r → Bool => bandEvent (c := c) s t
  have hD : MeasurableSet D := (measurable_boardValue hr hc) measurableSet_Iic
  have hL (s) : MeasurableSet (L s) := (hinv s).measurable hD
  have hK (s) : MeasurableSet (K s) := (bandEvent_closed (c := c) s t).measurableSet
  have hold (b : Board r c) :
      (∑ s : Fin r → Bool, (L s).indicator (fun _ => (1 : ℝ≥0∞)) b) =
      (∑ s : Fin r → Bool, (K s).indicator (fun _ => (1 : ℝ≥0∞)) b) := by
    have h := congrArg (fun m : ℕ => (m : ℝ≥0∞)) (count_boards hr hc b ht)
    push_cast at h
    simpa [L, K, D, Set.indicator_apply, apply_ite] using h
  have avg (F : (Fin r → Bool) → Set (Board r c)) (hm : ∀ s, MeasurableSet (F s)) :
      (∫⁻ b, ∑ s, (F s).indicator (fun _ => (1 : ℝ≥0∞)) b ∂ν) = ∑ s, ν (F s) := by
    rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm i))]
    exact Finset.sum_congr rfl (fun i _ => lintegral_indicator_one (hm i))
  have h := (avg L hL).symm.trans ((lintegral_congr hold).trans (avg K hK))
  have hl (s) : ν (L s) = ν D := (hinv s).measure_preimage hD.nullMeasurableSet
  simpa [hl, Fintype.card_fun, nsmul_eq_mul, D, K] using h

theorem iid_band_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ≥0∞) ^ r * iid μ r c ((boardValue hr hc) ⁻¹' Iic t) =
      ∑ s : Fin r → Bool, iid μ r c (bandEvent s t) := by
  apply band_law_of_invariance hr hc _ _ ht
  intro s
  let u := fun (i : Fin r) (x : ℝ) => if s i then x else -x
  have h (i : Fin r) : MeasurePreserving (u i) μ μ := by
    cases e : s i
    · simpa [u, e] using hsymm
    · simpa [u, e] using MeasurePreserving.id μ
  exact preserve_coordinates (Measure.pi fun _ : Fin r => μ)
    (fun _ : Fin c => fun x i => u i (x i)) (fun _ => preserve_coordinates μ u h)

private noncomputable def maskedMax {r c : ℕ} (hr : 0 < r)
    (s : Fin r → Bool) (b : Board r c) (q : Fin c → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    (fun i => if s i then 0 else |∑ j, b j i * q j|)

private theorem maskedMax_attained {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (s : Fin r → Bool) (b : Board r c) :
    ∃ q ∈ stdSimplex ℝ (Fin c), IsMinOn (maskedMax hr s b) (stdSimplex ℝ (Fin c)) q := by
  apply (isCompact_stdSimplex (Fin c)).exists_isMinOn
  · exact ⟨_, single_mem_stdSimplex ℝ (⟨0, hc⟩ : Fin c)⟩
  · apply Continuous.continuousOn
    apply Continuous.finset_sup'_apply
    intro i _
    cases h : s i
    · simp only [Bool.false_eq_true, if_false]
      exact continuous_abs.comp (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
    · simp only [ite_true]
      exact continuous_const

/-- Minimum infinity norm of the selected row payoffs over the probability simplex. -/
noncomputable def bandDistance {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (s : Fin r → Bool) (b : Board r c) : ℝ :=
  maskedMax hr s b (Classical.choose (maskedMax_attained hr hc s b))

theorem bandDistance_nonneg {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (s : Fin r → Bool) (b : Board r c) :
    0 ≤ bandDistance hr hc s b := by
  apply Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0,hr⟩ : Fin r))
  split <;> first | exact le_rfl | exact abs_nonneg _

theorem bandDistance_sublevel {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (s : Fin r → Bool)
    {t : ℝ} (ht : 0 ≤ t) : (bandDistance hr hc s) ⁻¹' Iic t = bandEvent (c := c) s t := by
  ext b
  let q := Classical.choose (maskedMax_attained hr hc s b)
  obtain ⟨hq, hm⟩ := Classical.choose_spec (maskedMax_attained hr hc s b)
  constructor
  · intro h
    refine ⟨q, hq, fun i hi => ?_⟩
    have hmax : maskedMax hr s b q ≤ t := h
    exact (by simpa only [hi, Bool.false_eq_true, if_false] using
      (Finset.sup'_le_iff ..).mp hmax i (Finset.mem_univ i))
  · rintro ⟨z,hz,h⟩
    change maskedMax hr s b q ≤ t
    have hmin : maskedMax hr s b q ≤ maskedMax hr s b z := hm hz
    apply hmin.trans
    apply (Finset.sup'_le_iff ..).mpr
    intro i _
    cases hi : s i
    · exact h i hi
    · exact ht

/-- Equality of the CDFs at all real thresholds, including the atom at zero. -/
theorem iid_positive_value_bandDistance_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (t : ℝ) :
    (2 : ℝ≥0∞) ^ r * iid μ r c {b | max (boardValue hr hc b) 0 ≤ t} =
      ∑ s : Fin r → Bool, iid μ r c ((bandDistance hr hc s) ⁻¹' Iic t) := by
  by_cases ht : 0 ≤ t
  · simp_rw [bandDistance_sublevel hr hc _ ht]
    have he : {b | max (boardValue hr hc b) 0 ≤ t} = (boardValue hr hc) ⁻¹' Iic t := by
      ext; simp [max_le_iff, ht]
    rw [he]
    exact iid_band_law μ hsymm hr hc ht
  · have h₁ : {b | max (boardValue hr hc b) 0 ≤ t} = ∅ := by
      ext; simp [max_le_iff, ht]
    have h₂ (s : Fin r → Bool) : (bandDistance hr hc s) ⁻¹' Iic t = ∅ := by
      ext b
      change (bandDistance hr hc s b ≤ t) ↔ False
      exact ⟨fun h => ht ((bandDistance_nonneg hr hc s b).trans h), False.elim⟩
    rw [h₁]
    simp [h₂]


theorem measurable_bandDistance {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (s : Fin r → Bool) :
    Measurable (bandDistance hr hc s) := by
  apply measurable_of_Iic
  intro t
  by_cases ht : 0 ≤ t
  · rw [bandDistance_sublevel hr hc s ht]
    exact (bandEvent_closed s t).measurableSet
  · convert MeasurableSet.empty (α := Board r c) using 1
    ext b
    exact ⟨fun h => ht ((bandDistance_nonneg hr hc s b).trans h), False.elim⟩

/-- Equality of Borel laws. Dividing the sum by the mask count gives the
law for a uniform retention mask independent of the entries. -/
theorem iid_positive_value_bandDistance_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {r c : ℕ} (hr : 0 < r) (hc : 0 < c) :
    (2 : ℝ≥0)^r • (iid μ r c).map (fun b => max (boardValue hr hc b) 0) =
      ∑ s : Fin r → Bool, (iid μ r c).map (bandDistance hr hc s) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.smul_apply, Measure.map_apply ((measurable_boardValue hr hc).max measurable_const)
    measurableSet_Iic, Measure.finset_sum_apply]
  simp_rw [Measure.map_apply (measurable_bandDistance hr hc _) measurableSet_Iic]
  exact iid_positive_value_bandDistance_cdf μ hsymm hr hc t

end GameUniqueness.RectangularBand
