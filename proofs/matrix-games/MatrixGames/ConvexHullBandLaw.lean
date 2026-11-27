import MatrixGames.ConvexBandCounting
import MatrixGames.FiniteGameEndpointMoments

namespace GameUniqueness
open Set MeasureTheory
open scoped BigOperators ENNReal

namespace BandLaw
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def constraint (band : Bool) (t : ℝ) (f : E →ₗ[ℝ] ℝ) (flag : Bool) : Set E :=
  if band then (if flag then univ else Bands.strip f t)
  else (if flag then Bands.lower f t else Bands.upper f t)

def choices {n : ℕ} (band : Bool) (t : ℝ) (f : Fin n → E →ₗ[ℝ] ℝ)
    (C : Set E) (s : Fin n → Bool) : Set E :=
  {x | x ∈ C ∧ ∀ i, x ∈ constraint band t (f i) (s i)}

private theorem sum_split {n : ℕ} (g : (Fin (n+1) → Bool) → ℕ) :
    ∑ s, g s = (∑ s, g (Fin.cons true s)) + ∑ s, g (Fin.cons false s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp g, Fintype.sum_prod_type]
  exact Fintype.sum_bool _

theorem count_formula {n : ℕ} (t : ℝ) (f : Fin n → E →ₗ[ℝ] ℝ)
    (C : Set E) (band : Bool) :
    (∑ s, Bands.hit (choices band t f C s)) =
      (if band then Bands.bandCount t (List.ofFn f) C else Bands.signCount t (List.ofFn f) C) := by
  induction n generalizing C with
  | zero =>
    have he (s : Fin 0 → Bool) : choices band t f C s = C := by ext; simp [choices]
    simp [he, Bands.bandCount, Bands.signCount]
  | succ n ih =>
    rw [sum_split]
    have he (b : Bool) (s : Fin n → Bool) :
        choices band t f C (Fin.cons b s) =
          choices band t (fun i => f i.succ) (C ∩ constraint band t (f 0) b) s := by
      ext x
      simp [choices, Fin.forall_fin_succ, and_assoc]
    simp_rw [he]
    rw [ih, ih, List.ofFn_succ]
    cases band <;> simp [constraint, Bands.bandCount, Bands.signCount]

abbrev Board (n : ℕ) := Fin n → Fin n → ℝ

def flip {n : ℕ} (s : Fin n → Bool) (b : Board n) : Board n :=
  fun j i => if s i then b j i else -b j i

def bandEvent {n : ℕ} (s : Fin n → Bool) (t : ℝ) : Set (Board n) :=
  {b | ∃ q, IsStrategy q ∧ ∀ i, s i = false → |∑ j, b j i * q j| ≤ t}

private def forms {n : ℕ} (b : Board n) (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (Matrix.mulVecLin (fun i j => b j i))

private theorem flip_feasible {n : ℕ} (hn : 0 < n) (b : Board n) (t : ℝ) :
    boardValue hn b ≤ t ↔ ∃ q, IsStrategy q ∧ ∀ i, rowPay (fun i j => b j i) q i ≤ t := by
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  constructor
  · exact fun ht => ⟨q,hq.1,fun i => (hq.2 i).trans ht⟩
  · rintro ⟨z,hz,hz'⟩
    by_contra! h
    have hl : t < ∑ j, z j * colPay (fun i j => b j i) p j :=
      weighted_strict_lower hz (fun j => h.trans_le (hp.2 j))
    simp_rw [mul_comm (z _) (colPay _ p _)] at hl
    rw [← expectedPay_comm] at hl
    have hu : (∑ i, p i * rowPay (fun i j => b j i) z i) ≤ t := calc
      _ ≤ ∑ i, p i * t := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hz' i) (hp.1.1 i)
      _ = t := by rw [← Finset.sum_mul, hp.1.2, one_mul]
    exact (not_lt_of_ge hu) hl

theorem count_boards {n : ℕ} (hn : 0 < n) (b : Board n) {t : ℝ} (ht : 0 ≤ t) :
    (∑ s : Fin n → Bool, (if boardValue hn (flip s b) ≤ t then 1 else 0 : ℕ)) =
      ∑ s : Fin n → Bool, (if b ∈ bandEvent s t then 1 else 0 : ℕ) := by
  classical
  let C := stdSimplex ℝ (Fin n)
  have hsign (s : Fin n → Bool) :
      (choices false t (forms b) C s).Nonempty ↔ boardValue hn (flip s b) ≤ t := by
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
  have hband (s : Fin n → Bool) :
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

theorem bandEvent_closed {n : ℕ} (s : Fin n → Bool) (t : ℝ) :
    IsClosed (bandEvent s t) := by
  let Q := ↥(stdSimplex ℝ (Fin n))
  let W : Set (Board n × Q) :=
    ⋂ i : Fin n, ⋂ (_ : s i = false), {z | |∑ j, z.1 j i * (z.2.1 j)| ≤ t}
  have hc : IsClosed W := by
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    apply continuous_abs.comp
    apply continuous_finset_sum
    intro j _
    have h₁ : Continuous (fun z : Board n × Q => z.1 j i) := by
      exact (continuous_apply i : Continuous (fun x : Fin n → ℝ => x i)).comp
        ((continuous_apply j : Continuous (fun x : Fin n → Fin n → ℝ => x j)).comp continuous_fst)
    have h₂ : Continuous (fun z : Board n × Q => z.2.1 j) :=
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
  exact isClosedMap_fst_of_compactSpace W hc

/-- Uniform average over all 2^n independent row masks, in unnormalized form. -/
theorem band_law_of_invariance {n : ℕ} (hn : 0 < n) (ν : Measure (Board n))
    (hinv : ∀ s : Fin n → Bool, MeasurePreserving (flip s) ν ν) {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ≥0∞) ^ n * ν ((boardValue hn) ⁻¹' Iic t) = ∑ s : Fin n → Bool, ν (bandEvent s t) := by
  classical
  let D := (boardValue hn) ⁻¹' Iic t
  let L := fun s : Fin n → Bool => (flip s) ⁻¹' D
  let K := fun s : Fin n → Bool => bandEvent s t
  have hD : MeasurableSet D := (measurable_boardValue hn) measurableSet_Iic
  have hL (s) : MeasurableSet (L s) := (hinv s).measurable hD
  have hK (s) : MeasurableSet (K s) := (bandEvent_closed s t).measurableSet
  have hold (b : Board n) :
      (∑ s : Fin n → Bool, (L s).indicator (fun _ => (1 : ℝ≥0∞)) b) =
      (∑ s : Fin n → Bool, (K s).indicator (fun _ => (1 : ℝ≥0∞)) b) := by
    have h := congrArg (fun m : ℕ => (m : ℝ≥0∞)) (count_boards hn b ht)
    push_cast at h
    simpa [L, K, D, Set.indicator_apply, apply_ite] using h
  have avg (F : (Fin n → Bool) → Set (Board n)) (hm : ∀ s, MeasurableSet (F s)) :
      (∫⁻ b, ∑ s, (F s).indicator (fun _ => (1 : ℝ≥0∞)) b ∂ν) = ∑ s, ν (F s) := by
    rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm i))]
    exact Finset.sum_congr rfl (fun i _ => lintegral_indicator_one (hm i))
  have h := (avg L hL).symm.trans ((lintegral_congr hold).trans (avg K hK))
  have hl (s) : ν (L s) = ν D := (hinv s).measure_preimage hD.nullMeasurableSet
  simpa [hl, Fintype.card_fun, nsmul_eq_mul, D, K] using h

theorem preserve_coordinates {α : Type*} [MeasurableSpace α] {I : Type*}
    [Fintype I] (μ : Measure α) [IsProbabilityMeasure μ] (f : I → α → α)
    (hf : ∀ i, MeasurePreserving (f i) μ μ) :
    MeasurePreserving (fun x i => f i (x i)) (Measure.pi fun _ : I => μ)
      (Measure.pi fun _ : I => μ) := by
  have hm : Measurable (fun (x : I → α) i => f i (x i)) :=
    measurable_pi_lambda _ (fun i => (hf i).measurable.comp (measurable_pi_apply i))
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : I → α) i => f i (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (f i) ⁻¹' s i) := by ext; rfl
  rw [he, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (hf i).measure_preimage (hs i).nullMeasurableSet

theorem iid_band_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ≥0∞) ^ n * iidColumns μ n ((boardValue hn) ⁻¹' Iic t) =
      ∑ s : Fin n → Bool, iidColumns μ n (bandEvent s t) := by
  apply band_law_of_invariance hn _ _ ht
  intro s
  let u := fun (i : Fin n) (x : ℝ) => if s i then x else -x
  have h (i : Fin n) : MeasurePreserving (u i) μ μ := by
    cases e : s i
    · simpa [u, e] using hsymm
    · simpa [u, e] using MeasurePreserving.id μ
  exact preserve_coordinates (Measure.pi fun _ : Fin n => μ)
    (fun _ : Fin n => fun x i => u i (x i)) (fun _ => preserve_coordinates μ u h)

private noncomputable def maskedMax {n : ℕ} (hn : 0 < n)
    (s : Fin n → Bool) (b : Board n) (q : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i => if s i then 0 else |∑ j, b j i * q j|)

private theorem maskedMax_attained {n : ℕ} (hn : 0 < n) (s : Fin n → Bool) (b : Board n) :
    ∃ q ∈ stdSimplex ℝ (Fin n), IsMinOn (maskedMax hn s b) (stdSimplex ℝ (Fin n)) q := by
  apply (isCompact_stdSimplex (Fin n)).exists_isMinOn
  · exact ⟨_, single_mem_stdSimplex ℝ (⟨0, hn⟩ : Fin n)⟩
  · apply Continuous.continuousOn
    apply Continuous.finset_sup'_apply
    intro i _
    cases h : s i
    · simp only [Bool.false_eq_true, if_false]
      exact continuous_abs.comp (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
    · simp only [ite_true]
      exact continuous_const

/-- Minimum infinity norm of the selected row payoffs over the probability simplex. -/
noncomputable def bandDistance {n : ℕ} (hn : 0 < n) (s : Fin n → Bool) (b : Board n) : ℝ :=
  maskedMax hn s b (Classical.choose (maskedMax_attained hn s b))

theorem bandDistance_nonneg {n : ℕ} (hn : 0 < n) (s : Fin n → Bool) (b : Board n) :
    0 ≤ bandDistance hn s b := by
  apply Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0,hn⟩ : Fin n))
  split <;> first | exact le_rfl | exact abs_nonneg _

theorem bandDistance_sublevel {n : ℕ} (hn : 0 < n) (s : Fin n → Bool)
    {t : ℝ} (ht : 0 ≤ t) : (bandDistance hn s) ⁻¹' Iic t = bandEvent s t := by
  ext b
  let q := Classical.choose (maskedMax_attained hn s b)
  obtain ⟨hq, hm⟩ := Classical.choose_spec (maskedMax_attained hn s b)
  constructor
  · intro h
    refine ⟨q, hq, fun i hi => ?_⟩
    have hmax : maskedMax hn s b q ≤ t := h
    exact (by simpa only [hi, Bool.false_eq_true, if_false] using
      (Finset.sup'_le_iff ..).mp hmax i (Finset.mem_univ i))
  · rintro ⟨z,hz,h⟩
    change maskedMax hn s b q ≤ t
    have hmin : maskedMax hn s b q ≤ maskedMax hn s b z := hm hz
    apply hmin.trans
    apply (Finset.sup'_le_iff ..).mpr
    intro i _
    cases hi : s i
    · exact h i hi
    · exact ht

/-- Equality of the CDFs at all real thresholds, including the atom at zero. -/
theorem iid_positive_value_bandDistance_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n)
    (t : ℝ) :
    (2 : ℝ≥0∞) ^ n * iidColumns μ n {b | max (boardValue hn b) 0 ≤ t} =
      ∑ s : Fin n → Bool, iidColumns μ n ((bandDistance hn s) ⁻¹' Iic t) := by
  by_cases ht : 0 ≤ t
  · simp_rw [bandDistance_sublevel hn _ ht]
    have he : {b | max (boardValue hn b) 0 ≤ t} = (boardValue hn) ⁻¹' Iic t := by
      ext; simp [max_le_iff, ht]
    rw [he]
    exact iid_band_law μ hsymm hn ht
  · have h₁ : {b | max (boardValue hn b) 0 ≤ t} = ∅ := by
      ext; simp [max_le_iff, ht]
    have h₂ (s : Fin n → Bool) : (bandDistance hn s) ⁻¹' Iic t = ∅ := by
      ext b
      change (bandDistance hn s b ≤ t) ↔ False
      exact ⟨fun h => ht ((bandDistance_nonneg hn s b).trans h), False.elim⟩
    rw [h₁]
    simp [h₂]

end BandLaw
end GameUniqueness
