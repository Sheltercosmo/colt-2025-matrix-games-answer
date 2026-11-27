import MatrixGames.EquilibriumCertificates.PilotFallback
import MatrixGames.EquilibriumCertificates.WeightedBlockContrast
import MatrixGames.EquilibriumCertificates.UnilateralDesign
import MatrixGames.EquilibriumCertificates.StrategyEnergy

/-! # One common observation block for all normalized deviations -/
open EquilibriumCertificates
namespace GameUniqueness.EquilibriumCertificates.SharpPilot
open AdaptiveExperiment BlockContrast MeasureTheory ProbabilityTheory Real Set
open EquilibriumCertificates
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}
abbrev C (n m : ℕ) := Cell n m
abbrev J (n m : ℕ) := Fin n ⊕ Fin m

def count (w : C n m → ℝ) (t : ℝ) (a : C n m) := ⌈t*w a⌉₊
abbrev Slots (w : C n m → ℝ) (t : ℝ) := Σ a, Fin (count w t a)
abbrev size (w : C n m → ℝ) (t : ℝ) := Fintype.card (Slots w t)

def design (w d : C n m → ℝ) (t : ℝ) : Design n m (size w t) where
  cell j := ((Fintype.equivFin (Slots w t)).symm j).1
  weight j := let a := ((Fintype.equivFin (Slots w t)).symm j).1
              d a / count w t a

theorem size_le (w : C n m → ℝ) {t : ℝ} (wt : ∀ a, 0<w a) (hn : ∑ a, w a=1) (ht : 0<t) :
    (size w t : ℝ) ≤ t+(n*m:ℕ) := by
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => (Nat.ceil_lt_add_one (mul_pos ht (wt a)).le).le)
  simp only [size,Slots,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,count]
  refine H.trans_eq ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hn,mul_one]
  simp [C,Cell]

theorem design_target (w d : C n m → ℝ) {t : ℝ} (wt : ∀ a, 0<w a) (ht : 0<t)
    (B : Fin n → Fin m → ℝ) : target (design w d t) B = deviationGain d (Function.uncurry B) := by
  unfold target
  rw [←Equiv.sum_comp (Fintype.equivFin (Slots w t))]
  simp only [design,Equiv.symm_apply_apply,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold deviationGain
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hp : 0<(count w t a:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (mul_pos ht (wt a)))
  change (count w t a:ℝ)*(d a / count w t a * B a.1 a.2) = _
  field_simp
  exact Or.inl rfl

theorem proxy_le (w d : C n m → ℝ) {t : ℝ} (wt : ∀ a, 0<w a) (ht : 0<t) (c : ℝ≥0) :
    (proxy (design w d t) c : ℝ) ≤ (c:ℝ)*designVariance w d / t := by
  change (↑(∑ j, _ : ℝ≥0) : ℝ) ≤ _
  push_cast
  rw [←Equiv.sum_comp (Fintype.equivFin (Slots w t))]
  simp only [design,Equiv.symm_apply_apply,sqNN,NNReal.coe_mk]
  change (∑ u : Slots w t, (d u.1 / count w t u.1)^2*(c:ℝ)) ≤ _
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold designVariance
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro a _
  have hp : 0<(count w t a:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (mul_pos ht (wt a)))
  have le : t*w a ≤ (count w t a:ℝ) := Nat.le_ceil _
  have bound := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg (d a)) c.2) (mul_pos ht (wt a)) le
  calc
    _ = ((d a)^2*(c:ℝ))/(count w t a) := by field_simp; ring
    _ ≤ _ := bound
    _ = _ := by field_simp [ht.ne',(wt a).ne']; ring

def shift (d : C n m → ℝ) (A B : Fin n → Fin m → ℝ) :=
  deviationGain d (Function.uncurry B) - deviationGain d (Function.uncurry A)

private theorem shift_scale (a : ℝ) (d : C n m → ℝ) (A B : Fin n → Fin m → ℝ) :
    shift (fun i => a*d i) A B = a*shift d A B := by
  simp only [shift,deviationGain, mul_sub,Finset.mul_sum,mul_assoc]

theorem invalid_shift {A B : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε)
    (he : 0<ε) (bad : ¬ Good B ε x.p x.q) : ∃ j, 1 ≤ shift (normalizedDeviation x j) A B := by
  by_contra! small
  apply bad (strict_good (A:=B) (ε:=ε) (StrictAnswer.mk x.p x.q x.rowStrategy x.colStrategy ?_ ?_) he.le)
  · intro i hi
    have h := small (Sum.inl i)
    change shift (fun c => rowScale x i * rowDeviation x.p x.q i c) A B < 1 at h
    rw [shift_scale,rowScale,if_pos hi,one_div,inv_mul_eq_div,shift,rowDeviation_gain,rowDeviation_gain] at h
    have v := (div_lt_one (x.rowStrict i hi)).mp h
    unfold rowSlack at *
    linarith
  · intro j hj
    have h := small (Sum.inr j)
    change shift (fun c => colScale x j * colDeviation x.p x.q j c) A B < 1 at h
    rw [shift_scale,colScale,if_pos hj,one_div,inv_mul_eq_div,shift,colDeviation_gain,colDeviation_gain] at h
    have v := (div_lt_one (x.colStrict j hj)).mp h
    unfold colSlack at *
    linarith

variable [NeZero n] [NeZero m]

def visit (w : C n m → ℝ) (t : ℝ) (u : ℕ) : C n m :=
  if hu : u<size w t then ((Fintype.equivFin (Slots w t)).symm ⟨u,hu⟩).1 else default

def statistic (w d : C n m → ℝ) (t : ℝ) (x : Past) : ℝ := ∑ j : Fin (size w t), (design w d t).weight j*x.2 j

def test {A : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (w : C n m → ℝ) (t margin : ℝ) : Set Past :=
  {z | ∀ j, statistic w (normalizedDeviation x j) t z - deviationGain (normalizedDeviation x j) (Function.uncurry A) < margin}

omit [NeZero n] [NeZero m] in
theorem test_measurable {A : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (w : C n m → ℝ) (t margin : ℝ) :
    MeasurableSet (test x w t margin) := by
  unfold test
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter; intro j
  apply measurableSet_lt _ measurable_const
  unfold statistic
  fun_prop

def passEvent {A : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (w : C n m → ℝ) (t margin : ℝ) :=
  pilotPass (size w t) (visit w t) (x.p,x.q) (test x w t margin) (test_measurable x w t margin)

theorem pass_iff {A : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (w : C n m → ℝ) (t margin : ℝ)
    (ω : Tape n m) : ω∈passEvent x w t margin ↔ ∀ j, read (design w (normalizedDeviation x j) t) 0 ω -
      deviationGain (normalizedDeviation x j) (Function.uncurry A) < margin := by
  let M := size w t
  let S := test x w t margin
  let Q := fixedPilot M (visit w t) (x.p,x.q) S (test_measurable x w t margin)
  have eq (d : C n m → ℝ) : statistic w d t (atStage Q ω M) = read (design w d t) 0 ω := by
    apply Finset.sum_congr rfl
    intro u _
    change (design w d t).weight u * (atStage Q ω M).2 u = _
    rw [pilot_sample M (visit w t) (x.p,x.q) S (test_measurable x w t margin) ω u]
    simp only [addr,design,visit,dif_pos u.isLt,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
  change (∀ j, statistic w (normalizedDeviation x j) t (atStage Q ω M) - _ < margin) ↔ _
  simp_rw [eq]

omit [NeZero n] [NeZero m] in
theorem one_tail (w d : C n m → ℝ) {t V z : ℝ} (wt : ∀ a, 0<w a) (ht : 0<t)
    (hV : 0<V) (bound : designVariance w d ≤ V) (hz : 0<z) {B : Fin n → Fin m → ℝ}
    {c : ℝ≥0} (hc : 0<c) (E : CellLaws B c) :
    (law E).real {ω | z < |read (design w d t) 0 ω - deviationGain d (Function.uncurry B)|} ≤
      2*exp (-(z^2)*t/(2*c*V)) := by
  let v : ℝ≥0 := ⟨(c:ℝ)*V/t,by positivity⟩
  have vp : 0<v := by change (0:ℝ) < (c:ℝ)*V/t; positivity
  have ub : proxy (design w d t) c ≤ v := by
    change ((proxy (design w d t) c:ℝ≥0):ℝ) ≤ _
    exact (proxy_le w d wt ht c).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound c.2) ht.le)
  have H := weighted_tail_at (design w d t) E (d:=3*z) (mul_pos (by norm_num) hz) ub vp 0
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  unfold SequentialContrast.ratio at r
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (pow_nonneg (exp_pos _).le _))] at r
  have az (ω : Tape n m) : SequentialContrast.average (read (design w d t)) 0 ω = read (design w d t) 0 ω := by
    simp [SequentialContrast.average,Fin.sum_univ_succ]
  simp only [az,Finset.univ_unique,Finset.sum_singleton,Fin.default_eq_zero,
    zero_add,Nat.cast_one,div_one,SequentialContrast.ratio,pow_one,design_target w d wt ht,
    show 3*z/3=z by ring] at r
  have al : -(z^2)/(2*(c*V/t)) = -(z^2)*t/(2*c*V) := by field_simp; ring
  simpa only [Fin.sum_univ_one,Fin.val_zero,v,NNReal.coe_mk,al,measureReal_def] using r


/-- An invalid answer has a single witness; its type-I error does not
accumulate over the other simultaneous tests. -/
theorem false_accept {A B : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (he : 0<ε)
    (w : C n m → ℝ) (wt : ∀ a, 0<w a) {t V margin : ℝ} (ht : 0<t) (hV : 0<V)
    (bound : ∀ j, designVariance w (normalizedDeviation x j) ≤ V) (hm : margin<1)
    {c : ℝ≥0} (hc : 0<c) (E : CellLaws B c) (bad : ¬ Good B ε x.p x.q) :
    law E (passEvent x w t margin) ≤ ENNReal.ofReal (2*exp (-((1-margin)^2)*t/(2*c*V))) := by
  obtain ⟨j,hj⟩ := invalid_shift x he bad
  let d := normalizedDeviation x j
  have H := one_tail w d wt ht hV (bound j) (sub_pos.mpr hm) hc E
  have sub : passEvent x w t margin ⊆ {ω | 1-margin < |read (design w d t) 0 ω-deviationGain d (Function.uncurry B)|} := by
    intro ω h
    have htest := (pass_iff x w t margin ω).1 h j
    change read (design w d t) 0 ω - deviationGain d (Function.uncurry A)<margin at htest
    change 1≤deviationGain d (Function.uncurry B) - deviationGain d (Function.uncurry A) at hj
    change 1-margin < |read (design w d t) 0 ω-deviationGain d (Function.uncurry B)|
    apply lt_abs.mpr; right; linarith
  have ub := (measureReal_mono (μ:=law E) sub).trans H
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal ub

/-- Under the named matrix the probability of invoking the fallback decays
exponentially, uniformly over every admissible cell law. -/
theorem named_reject {A : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε)
    (w : C n m → ℝ) (wt : ∀ a, 0<w a) {t V margin : ℝ} (ht : 0<t) (hV : 0<V)
    (bound : ∀ j, designVariance w (normalizedDeviation x j) ≤ V) (hm : 0<margin)
    {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    law E (passEvent x w t margin)ᶜ ≤ ENNReal.ofReal (((n:ℝ)+m)*2*exp (-((margin/2)^2)*t/(2*c*V))) := by
  let X (j : J n m) (ω : Tape n m) := read (design w (normalizedDeviation x j) t) 0 ω -
    deviationGain (normalizedDeviation x j) (Function.uncurry A)
  let F (j : J n m) := {ω | margin/2 < |X j ω|}
  have sub : (passEvent x w t margin)ᶜ ⊆ ⋃ j, F j := by
    intro ω h
    have h' : ¬∀ j, X j ω < margin := fun all => h ((pass_iff x w t margin ω).2 all)
    push_neg at h'
    obtain ⟨j,neg⟩ := h'
    apply mem_iUnion.mpr; refine ⟨j,?_⟩
    change margin/2 < |X j ω|
    exact (show margin/2 < margin by linarith).trans_le (neg.trans (le_abs_self _))
  have H := (measureReal_mono (μ:=law E) sub).trans ((measureReal_iUnion_fintype_le F).trans
    (Finset.sum_le_sum (fun j _ => one_tail w (normalizedDeviation x j) wt ht hV (bound j) (half_pos hm) hc E)))
  simpa only [J,Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    ←mul_assoc,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal H
end
end GameUniqueness.EquilibriumCertificates.SharpPilot
