import MatrixGames.RectangularCoverFormula

/-! The exact parity formula and an exponential tie estimate on iid
rectangular games. Both dimensions in the estimate are unrestricted. -/
namespace GameUniqueness.RectangularTie
open Set MeasureTheory
open RectangularBand (Board iid)
open RectangularCover (flipBoard signed_board_count iid_preserves_flipBoard)
open RankGame (gameRankSum_submatrices selectedMatrix)
open scoped Classical ENNReal BigOperators

private def reflected {m n : ℕ} (b : Board m n) : Board n m := fun j i => -b i j

private theorem reflected_value {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    RectangularBand.boardValue hn hm (reflected b) = -RectangularBand.boardValue hm hn b := by
  obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hm hn b
  obtain ⟨p',q',hp',hq'⟩ := RectangularBand.boardValue_spec hn hm (reflected b)
  apply saddle_value_unique hp' hq' (p' := q) (q' := p)
  · refine ⟨hq.1,fun j => ?_⟩
    simpa [reflected,colPay,rowPay,mul_neg,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hq.2 j)
  · refine ⟨hp.1,fun i => ?_⟩
    simpa [reflected,colPay,rowPay,neg_mul,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hp.2 i)

theorem positive_board_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if 0 < RectangularBand.boardValue hm hn (flipBoard r c b) then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
  have e (r : Fin m → Bool) (c : Fin n → Bool) : flipBoard c r (reflected b) = reflected (flipBoard r c b) := by
    ext j i
    dsimp [flipBoard, flipped, reflected]
    ring
  have h := (signed_board_count hn hm (reflected b)).trans (gameRankSum_submatrices (reflected b))
  simp_rw [e, reflected_value, neg_lt_zero] at h
  rw [Finset.sum_comm, h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  have hm : selectedMatrix (reflected b) J I = -(selectedMatrix b I J).transpose := rfl
  rw [hm]
  have hneg (M : Matrix (↑J) (↑I) ℝ) : (-M).mulVecLin = -M.mulVecLin := by
    ext x i
    simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  rw [hneg, LinearMap.range_neg]
  change (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).transpose.rank) = _
  rw [Matrix.rank_transpose]

private theorem parity_local {i j r : ℕ} (hi : r ≤ i) (hj : r ≤ j) :
    (1 : ℤ) + (-1 : ℤ) ^ (i+j) - (-1 : ℤ) ^ (i-r) - (-1 : ℤ) ^ (j-r) =
      if i % 2 = j % 2 ∧ (min i j - r) % 2 = 1 then 4 else 0 := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> norm_num <;> omega

def oddDefect {m n : ℕ} (b : Board m n) (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  I.card % 2 = J.card % 2 ∧ (min I.card J.card - (selectedMatrix b I J).rank) % 2 = 1

theorem zero_board_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if RectangularBand.boardValue hm hn (flipBoard r c b) = 0 then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℤ) else 0) := by
  classical
  let V := fun r c => RectangularBand.boardValue hm hn (flipBoard r c b)
  have hneg := (signed_board_count hm hn b).trans (gameRankSum_submatrices b)
  have hpos := positive_board_count hm hn b
  have partition (r c) : (if V r c = 0 then (1 : ℤ) else 0) =
      1 - (if V r c < 0 then 1 else 0) - (if 0 < V r c then 1 else 0) := by
    rcases lt_trichotomy (V r c) 0 with h|h|h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, h.ne', not_lt_of_ge h.le]
  have hj : (∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card) = 0 := by
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simpa using Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.univ_nonempty (α := Fin n))
  have hcross : (∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (I.card + J.card)) = 0 := by
    simp_rw [pow_add, ← Finset.mul_sum, hj, mul_zero, Finset.sum_const_zero]
  change (∑ r, ∑ c, (if V r c = 0 then (1 : ℤ) else 0)) = _
  simp_rw [partition, Finset.sum_sub_distrib]
  dsimp only [V]
  rw [hneg,hpos]
  have hid (I : Finset (Fin m)) (J : Finset (Fin n)) := parity_local
    (show (selectedMatrix b I J).rank ≤ I.card by simpa using (selectedMatrix b I J).rank_le_card_height)
    (show (selectedMatrix b I J).rank ≤ J.card by simpa using (selectedMatrix b I J).rank_le_card_width)
  have step (I : Finset (Fin m)) (J : Finset (Fin n)) :
      (if oddDefect b I J then (4 : ℤ) else 0) =
      1 + (-1 : ℤ) ^ (I.card + J.card) - (-1 : ℤ) ^ (I.card - (selectedMatrix b I J).rank) -
        (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
    rw [hid]
    by_cases h : oddDefect b I J <;> simp_all [oddDefect]
  simp_rw [step,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hcross,add_zero]
  simp [Fintype.card_fun,Matrix.rank]

theorem iid_tie_rank_parity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ n * iid μ m n {b | RectangularBand.boardValue hm hn b = 0}) =
      ∫⁻ b, ∑ I : Finset (Fin m), ∑ J : Finset (Fin n),
        (if oddDefect b I J then (4 : ℝ≥0∞) else 0) ∂(iid μ m n) := by
  classical
  let ν := iid μ m n
  let S : Set (Board m n) := {b | RectangularBand.boardValue hm hn b = 0}
  have hS : MeasurableSet S := (RectangularBand.measurable_boardValue hm hn) (measurableSet_singleton 0)
  let D := fun (r : Fin m → Bool) (c : Fin n → Bool) => flipBoard r c ⁻¹' S
  have hinv := iid_preserves_flipBoard μ hsymm (m := m) (n := n)
  have hD (r c) : MeasurableSet (D r c) := (hinv r c).measurable hS
  let F := fun (r : Fin m → Bool) (c : Fin n → Bool) => (D r c).indicator (fun _ => (1 : ℝ≥0∞))
  have hmF (r c) : Measurable (F r c) := measurable_const.indicator (hD r c)
  have hpoint (b : Board m n) : (∑ r, ∑ c, F r c b) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℝ≥0∞) else 0) := by
    have hnat : (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if RectangularBand.boardValue hm hn (flipBoard r c b) = 0 then 1 else 0 : ℕ)) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℕ) else 0) := by
      apply Int.ofNat_inj.mp
      simpa [apply_ite] using zero_board_count hm hn b
    have hc := congrArg (fun m : ℕ => (m : ℝ≥0∞)) hnat
    simpa [F,D,S,Set.indicator_apply,apply_ite] using hc
  rw [← lintegral_congr hpoint, lintegral_finset_sum _ (fun r _ => Finset.measurable_sum _ (fun c _ => hmF r c))]
  have hrow (r : Fin m → Bool) : (∫⁻ b, ∑ c, F r c b ∂ν) = (2 : ℝ≥0∞)^n * ν S := by
    rw [lintegral_finset_sum _ (fun c _ => hmF r c)]
    have hh (c) : (∫⁻ b, F r c b ∂ν) = ν S :=
      (lintegral_indicator_one (hD r c)).trans ((hinv r c).measure_preimage hS.nullMeasurableSet)
    simp [hh, Fintype.card_fun, nsmul_eq_mul]
  change _ = ∑ r, (∫⁻ b, ∑ c, F r c b ∂ν)
  simp [hrow,Fintype.card_fun,nsmul_eq_mul,S,ν]


private noncomputable def emb {k n : ℕ} (I : Finset (Fin n)) (hk : k≤I.card) : Fin k ↪ Fin n :=
  (TieRates.pick I hk).trans ⟨Subtype.val,Subtype.val_injective⟩

private noncomputable def block {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (b : Board m n) : RankGame.Board (min I.card J.card) :=
  fun j i => b (emb J (min_le_right ..) j) (emb I (min_le_left ..) i)

private theorem block_defect {m n : ℕ} {b : Board m n} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (h : oddDefect b I J) : block I J b ∈ TieRates.singular _ := by
  by_contra no
  have det : Matrix.det (block I J b) ≠ 0 := no
  have full := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr det.isUnit)
  have rank := TieRates.rank_subblock (selectedMatrix b I J)
    (TieRates.pick I (min_le_left ..)) (TieRates.pick J (min_le_right ..))
  change (Matrix.transpose (block I J b)).rank ≤ _ at rank
  rw [Matrix.rank_transpose,full,Fintype.card_fin] at rank
  have defect := h.2
  omega

/-- The two independent masks retain their actual row and column sizes. -/
theorem singular_average (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    (2:ℝ)^m*(2^n*(iid μ m n).real {b | RectangularBand.boardValue hm hn b=0}) ≤
      4*∑ I : Finset (Fin m), ∑ J : Finset (Fin n),
        (iidColumns μ (min I.card J.card)).real (TieRates.singular _) := by
  let P := iid μ m n
  let E (I : Finset (Fin m)) (J : Finset (Fin n)) := (block I J) ⁻¹' TieRates.singular _
  have pres (I : Finset (Fin m)) (J : Finset (Fin n)) : MeasurePreserving (block I J) P
      (iidColumns μ (min I.card J.card)) :=
    RectangularCover.iid_select μ (emb I (min_le_left ..)) (emb J (min_le_right ..))
  have meas (I : Finset (Fin m)) (J : Finset (Fin n)) : MeasurableSet (E I J) :=
    (pres I J).measurable (TieRates.singular_measurable _)
  let g := fun (I : Finset (Fin m)) (J : Finset (Fin n)) => (E I J).indicator (fun _ => (4:ℝ≥0∞))
  have gm (I J) : Measurable (g I J) := measurable_const.indicator (meas I J)
  have bnd : (2:ℝ≥0∞)^m*(2^n*P {b | RectangularBand.boardValue hm hn b=0}) ≤
      ∫⁻ b, ∑ I, ∑ J, g I J b ∂P := by
    rw [iid_tie_rank_parity μ sym hm hn]
    apply lintegral_mono
    intro b
    apply Finset.sum_le_sum
    intro I _
    apply Finset.sum_le_sum
    intro J _
    by_cases h : oddDefect b I J
    · have inE : b∈E I J := block_defect h
      simp [h,g,inE]
    · simp [h]
  rw [lintegral_finset_sum _ (fun I _ => Finset.measurable_sum _ (fun J _ => gm I J))] at bnd
  simp_rw [lintegral_finset_sum _ (fun J _ => gm _ J)] at bnd
  let cost (I : Finset (Fin m)) (J : Finset (Fin n)) :=
    iidColumns μ (min I.card J.card) (TieRates.singular _)
  have each (I J) : (∫⁻ b, g I J b ∂P)=4*cost I J := by
    rw [show (∫⁻ b, g I J b ∂P)=4*P (E I J) from lintegral_indicator_const (meas I J) _]
    rw [(pres I J).measure_preimage (TieRates.singular_measurable _).nullMeasurableSet]
  simp_rw [each,←Finset.mul_sum] at bnd
  have nf (I J) : cost I J ≠ ∞ := by
    dsimp [cost,iidColumns]; exact measure_ne_top _ _
  have realbd := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (4:ℝ≥0∞)≠∞)
    (ENNReal.sum_ne_top.mpr (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => nf I J)))) bnd
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => nf I J)),
    ENNReal.toReal_sum (fun J _ => nf _ J)] using realbd

/-- Finite rectangular form of the square singularity transfer, with the
two binomial transforms before combining their exponential rates. -/
theorem finite_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {C b : ℝ} (hC : 0≤C) (hb : 0≤b)
    (sing : ∀ k : ℕ, (iidColumns μ k).real (TieRates.singular k) ≤ C*b^k)
    {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    (iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} ≤
      4*C*(((1+b)/2)^m+((1+b)/2)^n) := by
  have each (I : Finset (Fin m)) (J : Finset (Fin n)) :
      (iidColumns μ (min I.card J.card)).real (TieRates.singular _) ≤ C*(b^I.card+b^J.card) := by
    apply (sing _).trans (mul_le_mul_of_nonneg_left _ hC)
    rcases le_total I.card J.card with h|h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hb _)
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg hb _)
  have total := (singular_average μ sym hm hn).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => each I J) (by norm_num))
  simp_rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at total
  simp only [←Finset.mul_sum,TieRates.weighted_subset_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at total
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^n) _ (by positivity)
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^m) _ (by positivity)
  apply total.trans_eq
  rw [div_pow,div_pow]
  field_simp
  ring

theorem singularity_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (C c : ℝ) (hC : 0<C) (hc : 0<c)
    (sing : ∀ k : ℕ, (iidColumns μ k).real (TieRates.singular k) ≤ C*Real.exp (-c*k)) :
    ∃ c'>0, ∀ (m n : ℕ) (hm : 0<m) (hn : 0<n),
      (iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} ≤
        8*C*Real.exp (-c'*(min m n:ℕ)) := by
  let b := Real.exp (-c)
  let a := (1+b)/2
  have hb : 0<b := Real.exp_pos _
  have ha : 0<a := by dsimp only [a]; positivity
  have ha' : a<1 := by have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc); dsimp [a,b]; linarith
  refine ⟨-Real.log a,neg_pos.mpr (Real.log_neg ha ha'),?_⟩
  intro m n hm hn
  have h := finite_transfer μ sym hC.le hb.le (fun k => by simpa [b,←Real.exp_nat_mul,mul_comm] using sing k) hm hn
  change _≤4*C*(a^m+a^n) at h
  have u := pow_le_pow_of_le_one ha.le ha'.le (min_le_left m n)
  have v := pow_le_pow_of_le_one ha.le ha'.le (min_le_right m n)
  rw [neg_neg,mul_comm (Real.log a),Real.exp_nat_mul,Real.exp_log ha]
  nlinarith only [h,mul_le_mul_of_nonneg_left (add_le_add u v) hC.le]

end GameUniqueness.RectangularTie
