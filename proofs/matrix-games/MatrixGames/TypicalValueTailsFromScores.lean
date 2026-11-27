import MatrixGames.FreshActionScoreTails
import MatrixGames.ValueMomentsFromTypicalTails

/-! A lower slope for deterministic moderate thresholds on typical boards
implies all the value tail inputs required for fixed-order moments. -/
namespace GameUniqueness.TypicalFromScores
open MeasureTheory Filter Set ActualSupport ActualDeletion Selector ScoreInversion ScoreTails AtomicBridge
open scoped Topology

/-- The finite deterministic score ceiling absorbs the additive rare-board
error in the mixed score bound, including equality at the test threshold. -/
theorem gaussian_score_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) :
    ∃ a > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t > (0:ℝ),
      (law μ (n+1) (n+1)).real {z | t ≤ |diffScore μ z|} ≤ K*Real.exp (-a*t^2) := by
  obtain ⟨c,hc,C,hC,H⟩ := mixed_diff_tail μ sym hd
  let a := min c (1/256)
  have ha : 0<a := lt_min hc (by norm_num)
  let K := C + 4*Real.exp (1/4) + Real.exp (a*64)
  refine ⟨a,ha,K,by dsimp [K]; positivity,?_⟩
  filter_upwards [H] with n hn t ht
  let P := law μ (n+1) (n+1)
  let N := n+1
  let E := {z : Flat N N | t ≤ |diffScore μ z|}
  change P.real E ≤ K*Real.exp (-a*t^2)
  by_cases large : t > Real.sqrt N
  · have emp : E = ∅ := eq_empty_iff_forall_not_mem.mpr fun z hz =>
      (not_le.mpr large) (le_trans hz (abs_diff_bound μ (Nat.succ_pos n) z))
    rw [emp,measureReal_empty]
    dsimp [K]; positivity
  have sq : t^2 ≤ (N:ℝ) := by
    have h := sq_le_sq' (show -Real.sqrt N≤t by linarith [Real.sqrt_nonneg (N:ℝ)]) (le_of_not_gt large)
    simpa only [Real.sq_sqrt (Nat.cast_nonneg N)] using h
  by_cases low : t≤8
  · apply (measureReal_le_one (μ := P)).trans
    have lower : 1 ≤ Real.exp (a*64)*Real.exp (-a*t^2) := by
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith [mul_nonneg ha.le (show 0≤64-t^2 by nlinarith [mul_nonneg (sub_nonneg.mpr low) (by linarith : 0≤8+t)])]
    exact lower.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [Real.exp_pos (1/4)]) (Real.exp_pos _).le)
  have inc : E ⊆ {z | t/2+2 < |diffScore μ z|} := fun _ hz => lt_of_lt_of_le (by linarith : t/2+2<t) hz
  have upper := (measureReal_mono (μ := P) inc).trans (hn (t/2) (half_pos ht))
  let u := Real.exp (-a*t^2)
  have ex : Real.exp (-c*((n:ℝ)+1)) ≤ u := by
    apply Real.exp_le_exp.mpr
    have bound := mul_le_mul (min_le_left c (1/256:ℝ)) sq (sq_nonneg t) hc.le
    dsimp [N] at bound
    push_cast at bound
    linarith
  have gauss : Real.exp (1/4-(t/2)^2/64) ≤ Real.exp (1/4)*u := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right c (1/256:ℝ)) (sq_nonneg t)]
  apply (upper.trans (add_le_add (mul_le_mul_of_nonneg_left ex hC.le)
    (mul_le_mul_of_nonneg_left gauss (by norm_num)))).trans
  change _ ≤ K*u
  dsimp only [K]
  nlinarith [mul_nonneg (Real.exp_pos (a*64)).le (Real.exp_pos (-a*t^2)).le]

private theorem inverse_abs (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (z : Flat N N) (m t : ℝ) (bounds : m*t ≤ threshold μ z t ∧ threshold μ z (-t) ≤ -(m*t))
    (hz : t < |scaledValue z|) : m*t ≤ |diffScore μ z| := by
  rw [diff_eq_threshold μ hN]
  rcases lt_abs.mp hz with ord|ord
  · exact (bounds.1.trans (threshold_mono μ z ord.le)).trans (le_abs_self _)
  · have h := (threshold_mono μ z (show scaledValue z ≤ -t by linarith)).trans bounds.2
    exact (show m*t ≤ -threshold μ z (scaledValue z) by linarith).trans (neg_le_abs _)

private def fromColumns {N : ℕ} (b : Fin N → Fin N → ℝ) : Flat N N := fun ij => b ij.2 ij.1
private theorem fromColumns_pres (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    MeasurePreserving fromColumns (iidColumns μ N) (law μ N N) :=
  (iidColumns_flatten μ N).comp (iidColumns_transpose μ N)

private theorem fromColumns_val {N : ℕ} (hn : 0<N) (b : Fin N → Fin N → ℝ) :
    scaledValue (fromColumns b) = (N:ℝ)*boardValue hn b := by
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  apply congrArg (fun x : ℝ => (N:ℝ)*x)
  exact saddle_value_unique (optimal (readBoard (fromColumns b))).1 (optimal _).2 hp hq

private theorem scaled_meas (N : ℕ) : Measurable (scaledValue (N := N)) :=
  measurable_const.mul (measurable_v.comp (by unfold readBoard; fun_prop))

/-- On a typical flat board the score threshold grows in both directions
between levels 1 and sqrt N. The initial exceptional sets may be arbitrary
sets; their measurable hulls have the same probability. -/
theorem of_slope (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1)
    (m : ℝ) (hm : 0<m) (D : (n : ℕ) → Set (Flat (n+1) (n+1))) (C₀ c₀ : ℝ)
    (hC₀ : 0≤C₀) (hc₀ : 0<c₀)
    (rare : ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real (D n) ≤ C₀*Real.exp (-c₀*(n+1)))
    (slope : ∀ᶠ n : ℕ in atTop, ∀ z ∉ D n, ∀ t : ℝ, 1 ≤ t → t ≤ Real.sqrt (n+1:ℕ) →
      m*t ≤ threshold μ z t ∧ threshold μ z (-t) ≤ -(m*t)) : Nonempty (TypicalValueBounds μ) := by
  obtain ⟨d,hd',K,hK,score⟩ := gaussian_score_tail μ sym hd
  let a := d*m^2
  have ha : 0<a := mul_pos hd' (sq_pos_of_pos hm)
  let N := fun n : ℕ => n+1
  let P := fun n => law μ (N n) (N n)
  let W := fun n => toMeasurable (P n) (D n)
  let V := fun n => {z : Flat (N n) (N n) | Real.sqrt (N n) < |scaledValue z|}
  let bad := fun n => W n ∪ V n
  have mb (n : ℕ) : MeasurableSet (bad n) := (measurableSet_toMeasurable _ _).union
    (measurableSet_lt measurable_const (scaled_meas _).abs)
  let E := fun n => fromColumns ⁻¹' bad n
  have pt (n : ℕ) (S : Set (Flat (N n) (N n))) (hm : MeasurableSet S) :
      (iidColumns μ (N n)).real (fromColumns ⁻¹' S) = (P n).real S :=
    congrArg ENNReal.toReal ((fromColumns_pres μ _).measure_preimage hm.nullMeasurableSet)
  refine ⟨⟨E,fun n => (fromColumns_pres μ _).measurable (mb n),C₀+K,min c₀ a,K+Real.exp a,a,
    lt_min hc₀ ha,by positivity,ha,?_,?_⟩⟩
  · filter_upwards [rare,slope,score] with n hr hs ht
    let s := Real.sqrt (N n)
    have sn : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.le_add_left 1 n)
    have inc : bad n ⊆ W n ∪ {z | m*s ≤ |diffScore μ z|} := by
      intro z hz
      by_cases h : z ∈ W n
      · exact Or.inl h
      · exact Or.inr (inverse_abs μ (Nat.succ_pos n) z m s (hs z
          (fun hh => h (subset_toMeasurable _ _ hh)) s sn le_rfl) (hz.resolve_left h))
    have w : (P n).real (W n) = (P n).real (D n) := congrArg ENNReal.toReal (measure_toMeasurable (D n))
    have bound := (measureReal_mono (μ := P n) inc).trans (measureReal_union_le _ _)
    rw [w] at bound
    have sc := ht (m*s) (mul_pos hm (zero_lt_one.trans_le sn))
    have id : -d*(m*s)^2 = -a*((n:ℝ)+1) := by
      rw [mul_pow,show s^2=(N n:ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp [N,a]; push_cast; ring
    rw [id] at sc
    have rate (r : ℝ) (h : min c₀ a ≤ r) : Real.exp (-r*((n:ℝ)+1)) ≤ Real.exp (-(min c₀ a)*((n:ℝ)+1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
    change (iidColumns μ (N n)).real (fromColumns ⁻¹' bad n) ≤ _
    rw [pt _ _ (mb n)]
    apply (bound.trans (add_le_add (hr.trans (mul_le_mul_of_nonneg_left (rate _ (min_le_left ..)) hC₀))
      (sc.trans (mul_le_mul_of_nonneg_left (rate _ (min_le_right ..)) hK.le)))).trans_eq
    ring
  · filter_upwards [slope,score] with n hs ht t hpos
    let T := (bad n)ᶜ ∩ {z : Flat (N n) (N n) | t < |scaledValue z|}
    have mT : MeasurableSet T := (mb n).compl.inter (measurableSet_lt measurable_const (scaled_meas _).abs)
    have eqn : (E n)ᶜ ∩ {b | t < |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b|} = fromColumns ⁻¹' T := by
      ext b
      change (_ ∧ t < |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b|) ↔ _ ∧ t < |scaledValue (fromColumns b)|
      rw [fromColumns_val (Nat.succ_pos n)]
      rfl
    rw [eqn,pt _ _ mT]
    by_cases low : t<1
    · apply (measureReal_le_one (μ := P n)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (Real.exp_pos _).le)
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith [mul_nonneg ha.le (show 0≤1-t^2 by nlinarith [mul_nonneg (sub_nonneg.mpr low.le) hpos.le])]
    by_cases high : Real.sqrt (N n) < t
    · have emp : T=∅ := eq_empty_iff_forall_not_mem.mpr fun z hz => hz.1 (Or.inr (high.trans hz.2))
      rw [emp,measureReal_empty]; positivity
    have inc : T ⊆ {z | m*t ≤ |diffScore μ z|} := fun z hz => inverse_abs μ (Nat.succ_pos n) z m t
      (hs z (fun hh => hz.1 (Or.inl (subset_toMeasurable _ _ hh))) t (le_of_not_gt low) (le_of_not_gt high)) hz.2
    have sc := ht (m*t) (mul_pos hm hpos)
    rw [show -d*(m*t)^2 = -a*t^2 by dsimp [a]; ring] at sc
    exact ((measureReal_mono (μ := P n) inc).trans sc).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)

def slopeFailure (μ : Measure ℝ) (m : ℝ) (n : ℕ) : Set (Flat (n+1) (n+1)) :=
  {z | ¬ ∀ t : ℝ, 1≤t → t≤Real.sqrt (n+1:ℕ) →
    m*t ≤ threshold μ z t ∧ threshold μ z (-t) ≤ -(m*t)}

/-- An exponential outer-probability bound for failure of the two stated
moderate slopes alone supplies the full typical-value tail structure. -/
theorem of_failure_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1)
    (m : ℝ) (hm : 0<m) (C c : ℝ) (hC : 0≤C) (hc : 0<c) (failure : ∀ᶠ n : ℕ in atTop,
      (law μ (n+1) (n+1)).real (slopeFailure μ m n) ≤ C*Real.exp (-c*(n+1))) :
    Nonempty (TypicalValueBounds μ) :=
  of_slope μ sym hd m hm (slopeFailure μ m) C c hC hc failure
    (.of_forall fun _ _ good => Classical.byContradiction good)

end GameUniqueness.TypicalFromScores
