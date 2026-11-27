import MatrixGames.EquilibriumCertificates.NamedCertificateFamily

/-! # Cost of the named equilibrium certificate

The sum of rounded support costs charges the exposed cells. The sum of squared
contrast norms divided by squared tolerances charges the inverse-square
unilateral margins. These bounds hold for boundary strategies as well. -/

namespace GameUniqueness.EquilibriumCertificates.NamedFamily
open AdaptiveExperiment BlockContrast RandomStartContrast
open _root_.EquilibriumCertificates
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {I : Type*} [Fintype I] {n m : ℕ}

theorem sum_side (w : I → ℝ) (f : Option I → ℝ) :
    (∑ j : SideIx w, f j.val) =
      (∑ i, if w i<1 then f (some i) else 0) + (if ∃ i, w i≤1/2 then f none else 0) := by
  classical
  rw [Finset.sum_coe_sort (sideSet w) f,sideSet,Finset.sum_filter,Fintype.sum_option]
  simp only [eligible]
  convert add_comm _ _ using 1
  congr 2

theorem side_difficulty (w s : I → ℝ) (light heavy : I → Cell n m → ℝ) (base : Cell n m → ℝ)
    (l : ∀ i, totalWeight (light i)=1) (b : totalWeight base=1)
    (h : ∀ i, totalWeight (heavy i)=2*(1-w i)) (pos : ∀ i, w i<1 → 0<s i) :
    (∑ j, difficulty (side w s light heavy base l b h pos j)) ≤
      128*∑ i, if w i<1 then (1-w i)^2/(s i)^2 else 0 := by
  classical
  let f (j : Option I) := (totalWeight (coef w light heavy base j))^2/(radius w s j)^2
  change (∑ j : SideIx w, f j.val) ≤ _
  rw [sum_side]
  have item (i : I) : (if w i<1 then f (some i) else 0) =
      (if w i≤1/2 then 16/(s i)^2 else if w i<1 then 16*(1-w i)^2/(s i)^2 else 0) := by
    by_cases hl : w i≤1/2
    · have hi : w i<1 := by linarith
      simp only [f,coef,radius,if_pos hi,if_pos hl,l,one_pow,div_pow,div_div_eq_mul_div]
      ring
    · by_cases hi : w i<1
      · simp only [f,coef,radius,if_neg hl,if_pos hi,h,mul_pow,div_pow,div_div_eq_mul_div]
        ring
      · simp only [if_neg hl,if_neg hi]
  simp_rw [item]
  by_cases ex : ∃ i, w i≤1/2
  · obtain ⟨j,hj,he,_⟩ := common_attained w s ex
    have eq : f none = 16/(s j)^2 := by
      simp only [f,coef,radius,b,he,one_pow,div_pow,div_div_eq_mul_div]
      ring
    rw [if_pos ex,eq]
    exact shared_precision_charge w s j hj
  · rw [if_neg ex,add_zero,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hl : ¬w i≤1/2 := fun h => ex ⟨i,h⟩
    rw [if_neg hl]
    by_cases hi : w i<1
    · rw [if_pos hi,if_pos hi,mul_div_assoc]
      have hz : 0≤(1-w i)^2/(s i)^2 := by positivity
      linarith
    · simp [hi]

theorem side_rounding (w s : I → ℝ) (hw : IsStrategy w)
    (light heavy : I → Cell n m → ℝ) (base : Cell n m → ℝ)
    (l : ∀ i, totalWeight (light i)=1) (b : totalWeight base=1)
    (h : ∀ i, totalWeight (heavy i)=2*(1-w i)) (pos : ∀ i, w i<1 → 0<s i)
    (a d : ℕ) (hl : ∀ i, (contrastSupport (light i)).card ≤ a)
    (hb : (contrastSupport base).card ≤ d)
    (hh : ∀ i, 1/2<w i → (contrastSupport (heavy i)).card ≤ d) :
    (∑ j, rounding (side w s light heavy base l b h pos j)) ≤ (Fintype.card I:ℝ)*a+2*d := by
  classical
  let f (j : Option I) : ℝ := (contrastSupport (coef w light heavy base j)).card
  change (∑ j : SideIx w, f j.val) ≤ _
  rw [sum_side]
  have item (i : I) : (if w i<1 then f (some i) else 0) ≤
      (a:ℝ) + (if 1/2<w i then (d:ℝ) else 0) := by
    by_cases hl' : w i≤1/2
    · have hi : w i<1 := by linarith
      simp only [if_pos hi,if_neg (not_lt.mpr hl'),add_zero,f,coef,if_pos hl']
      exact_mod_cast hl i
    · have ht := lt_of_not_ge hl'
      rw [if_pos ht]
      by_cases hi : w i<1
      · rw [if_pos hi]
        change ((contrastSupport (if w i≤1/2 then light i else heavy i)).card:ℝ) ≤ _
        rw [if_neg hl']
        exact (show ((contrastSupport (heavy i)).card:ℝ)≤d by exact_mod_cast hh i ht).trans (le_add_of_nonneg_left (Nat.cast_nonneg a))
      · simp [hi]; positivity
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => item i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  let J := Finset.univ.filter (fun i => 1/2<w i)
  have cd : J.card ≤ 1 := heavy_card_le_one hw J (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hd : (J.card:ℝ)*(d:ℝ)≤d := by exact_mod_cast ((Nat.mul_le_mul_right d cd).trans_eq (one_mul _))
  have hj : (∑ i, if 1/2<w i then (d:ℝ) else 0) = (J.card:ℝ)*d := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [hj] at sum
  have basele : (if ∃ i,w i≤1/2 then f none else 0) ≤ (d:ℝ) := by
    split
    · change ((contrastSupport base).card:ℝ) ≤ d
      exact_mod_cast hb
    · positivity
  linarith

variable {A : Fin n → Fin m → ℝ} {ε : ℝ}

def marginMass (x : StrictAnswer A ε) : ℝ :=
  (∑ i, if x.p i<1 then (1-x.p i)^2/(rowSlack A ε x.p x.q i)^2 else 0) +
  (∑ j, if x.q j<1 then (1-x.q j)^2/(colSlack A ε x.p x.q j)^2 else 0)

theorem marginMass_nonneg (x : StrictAnswer A ε) : 0≤marginMass x := by
  unfold marginMass
  apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;> split <;> positivity

theorem named_difficulty (x : StrictAnswer A ε) :
    (∑ i : Ix x, difficulty (assertions x i)) ≤ 128 * marginMass x := by
  rw [Fintype.sum_sum_type,marginMass,mul_add]
  exact add_le_add (side_difficulty _ _ _ _ _ (rowRead_l1 x.colStrategy)
    (baseRead_l1 x.rowStrategy x.colStrategy) (rowDeviation_l1 x.rowStrategy x.colStrategy) x.rowStrict)
    (side_difficulty _ _ _ _ _ (colRead_l1 x.rowStrategy)
    (baseRead_l1 x.rowStrategy x.colStrategy) (colDeviation_l1 x.rowStrategy x.colStrategy) x.colStrict)

theorem named_rounding (x : StrictAnswer A ε) :
    (∑ i : Ix x, rounding (assertions x i)) ≤ 6*(footprint x:ℝ) := by
  let a := (support x.p).card
  let b := (support x.q).card
  have hr : (∑ i, rounding (row x i)) ≤ (n:ℝ)*b + 2*(a*b:ℕ) := by
    have hh : ∀ i : Fin n, 1/2 < x.p i → (contrastSupport (rowDeviation x.p x.q i)).card≤a*b :=
      fun i hi => heavyRow_support x.rowStrategy x.colStrategy (by linarith)
    simpa only [Fintype.card_fin] using side_rounding _ _ x.rowStrategy _ _ _ _ _ _ _ b (a*b)
      (fun i => (rowRead_support x.colStrategy i).le)
      (baseRead_support x.rowStrategy x.colStrategy).le hh
  have hc : (∑ j, rounding (col x j)) ≤ (m:ℝ)*a + 2*(a*b:ℕ) := by
    have hh : ∀ j : Fin m, 1/2 < x.q j → (contrastSupport (colDeviation x.p x.q j)).card≤a*b :=
      fun j hj => heavyCol_support x.rowStrategy x.colStrategy (by linarith)
    simpa only [Fintype.card_fin] using side_rounding _ _ x.colStrategy _ _ _ _ _ _ _ a (a*b)
      (fun i => (colRead_support x.rowStrategy i).le)
      (baseRead_support x.rowStrategy x.colStrategy).le hh
  have ha : a≤n := by simpa only [a,Fintype.card_fin] using @Finset.card_le_univ (Fin n) _ (support x.p)
  have hb : b≤m := by simpa only [b,Fintype.card_fin] using @Finset.card_le_univ (Fin m) _ (support x.q)
  have rounded : (n:ℝ)*b + m*a + 4*(a*b:ℕ) ≤ 6*(cellCount n m a b : ℝ) := by
    exact_mod_cast shared_rounding_footprint ha hb
  rw [Fintype.sum_sum_type]
  change _ + _ ≤ _
  have he : footprint x = cellCount n m a b := by simp only [footprint,Fintype.card_fin,a,b]
  rw [he]
  exact (add_le_add hr hc).trans (by linarith)

theorem pointwise_named_upper [NeZero n] [NeZero m] (x : StrictAnswer A ε) (hε : 0<ε)
    {c : ℝ≥0} (hc : 0<c) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    pointwise A c ε δ ≤ 24*(footprint x : ℝ≥0∞) +
      9216*ENNReal.ofReal (Real.log (16/δ))*precision (Real.sqrt c) x := by
  have hlog : 0 ≤ Real.log (16/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have base := pointwise_le_named_sum x hε hc (show 0<δ/2 by linarith) (show δ/2≤1 by linarith)
  rw [add_halves,show 8/(δ/2)=16/δ by ring] at base
  have r := named_rounding x
  have p := named_difficulty x
  have pos : 0≤18*(c:ℝ)*Real.log (16/δ) := by positivity
  have bound := add_le_add r (mul_le_mul_of_nonneg_left p pos)
  have hh := mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤4)
  have alg : 4*(6*(footprint x:ℝ) + 18*(c:ℝ)*Real.log (16/δ)*(128*marginMass x)) =
      24*(footprint x:ℝ) + 9216*Real.log (16/δ)*((c:ℝ)*marginMass x) := by ring
  rw [alg] at hh
  have transformed := ENNReal.ofReal_le_ofReal hh
  have nonneg : 0≤(c:ℝ)*marginMass x := mul_nonneg c.coe_nonneg (marginMass_nonneg x)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
    ENNReal.ofReal_add (by positivity : 0≤24*(footprint x:ℝ))
      (by positivity : 0≤9216*Real.log (16/δ)*((c:ℝ)*marginMass x)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤24),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity : 0≤9216*Real.log (16/δ)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9216)] at transformed
  have pm : precision (Real.sqrt c) x = ENNReal.ofReal ((c:ℝ)*marginMass x) := by
    unfold precision marginMass
    rw [Real.sq_sqrt c.coe_nonneg]
  rw [pm]
  exact base.trans (by simpa only [ENNReal.ofReal_ofNat] using transformed)

/-- The named procedures realize the infimum of certificate costs up to a
universal numerical factor, with no dimension factor outside the footprint. -/
theorem pointwise_envelope_upper [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε : ℝ}
    (hε : 0<ε) {c : ℝ≥0} (hc : 0<c) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    pointwise A c ε δ ≤ 9216 * ⨅ x : StrictAnswer A ε,
      ((footprint x:ℝ≥0∞) + ENNReal.ofReal (Real.log (16/δ))*precision (Real.sqrt c) x) := by
  rw [ENNReal.mul_iInf_of_ne (by norm_num : (9216:ℝ≥0∞) ≠ 0) (by norm_num : (9216:ℝ≥0∞) ≠ ⊤)]
  apply le_iInf
  intro x
  rw [mul_add,←mul_assoc]
  exact (pointwise_named_upper x hε hc hδ hδ').trans
    (add_le_add_right (mul_le_mul_right' (by norm_num : (24:ℝ≥0∞)≤9216) _) _)

/-- The operational upper bound as a finite minimum over row and column
support budgets and their associated margin slopes. -/
theorem pointwise_support_budget_upper [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε : ℝ}
    (hε : 0<ε) {c : ℝ≥0} (hc : 0<c) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    pointwise A c ε δ ≤ 9216 * ⨅ b : Budget (Fin n) (Fin m),
      ((cellCount n m b.1.val b.2.val : ℝ≥0∞) +
        ENNReal.ofReal (Real.log (16/δ))*budgetSlope A ε (Real.sqrt c) b) := by
  have pos : 0<Real.log (16/δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
  have hh := pointwise_envelope_upper A hε hc hδ hδ'
  rw [support_envelope A ε (Real.sqrt c) (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top] at hh
  simpa only [Fintype.card_fin] using hh

end
end GameUniqueness.EquilibriumCertificates.NamedFamily
