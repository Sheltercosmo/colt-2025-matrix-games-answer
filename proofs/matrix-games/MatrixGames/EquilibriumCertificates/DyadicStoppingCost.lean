import MatrixGames.EquilibriumCertificates.DyadicCubeSearch

/-! # Expected stopping cost of dyadic cube search -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Dyadic
open MeasureTheory ProbabilityTheory Real Set CommonAnswer
open scoped ENNReal NNReal BigOperators
noncomputable section

def continued (P : Rule 2 2) (j : ℕ) : Set (Tape 2 2) := {ω | ¬stops P (time j) ω}

theorem measurable_continued (P : Rule 2 2) (j : ℕ) : MeasurableSet (continued P j) :=
  (stops_measurable P (time j)).compl

private theorem count_charges (P : Rule 2 2) (ω : Tape 2 2) {J : ℕ}
    (last : stops P (time J) ω) (l : ℕ) :
    count P ω ≤ time l + ∑ u ∈ Finset.range J,
      (continued P (l+u)).indicator (fun _ => (time (l+u):ℝ≥0∞)) ω := by
  classical
  have ex : ∃ t, stops P t ω := ⟨_,last⟩
  let t := Nat.find ex
  have first : firstStop P t ω := ⟨Nat.find_spec ex,fun i => Nat.find_min ex i.isLt⟩
  have tmax : t ≤ time (l+J) := (Nat.find_min' ex last).trans (time_mono.monotone (by omega))
  have rec (k:ℕ) : (min t (time (l+k)):ℕ) ≤ time l + ∑ u ∈ Finset.range k,
      (if ω∈continued P (l+u) then time (l+u) else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have double : time (l+(k+1)) = 2*time (l+k) := by simp [time,pow_succ,←Nat.add_assoc]; omega
      by_cases h : t ≤ time (l+k)
      · rw [min_eq_left h] at ih
        exact (min_le_left _ _).trans (by omega)
      · have earlier : time (l+k)<t := lt_of_not_ge h
        have yes : ω∈continued P (l+k) := first.2 ⟨_,earlier⟩
        rw [if_pos yes]
        rw [min_eq_right earlier.le] at ih
        exact (min_le_right _ _).trans (by rw [double]; omega)
  have bound := rec J
  rw [min_eq_left tmax] at bound
  rw [count_eq_firstStop _ _ first]
  have cast := (Nat.cast_le (α:=ℝ≥0∞)).mpr bound
  simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Set.indicator_apply] using cast

private theorem expected_charges (P : Rule 2 2) {A : Fin 2 → Fin 2 → ℝ} {c : ℝ≥0}
    (E : CellLaws A c) {J : ℕ} (last : ∀ ω, stops P (time J) ω) (l : ℕ) :
    expected P E ≤ time l + ∑ u ∈ Finset.range J, (time (l+u):ℝ≥0∞)*law E (continued P (l+u)) := by
  refine (lintegral_mono (fun ω => count_charges P ω (last ω) l)).trans_eq ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_finset_sum _ (fun u _ => measurable_const.indicator (measurable_continued P (l+u)))]
  congr 1
  apply Finset.sum_congr rfl; intro u _
  rw [lintegral_indicator (measurable_continued P (l+u)),setLIntegral_const]

private theorem continuation_tail {ε L : ℝ} {c : ℝ≥0} {A : Fin 2→Fin 2→ℝ}
    (E : CellLaws A c) (hc : 0<c) (he : 0<ε) (hL : 1≤L) {l : ℕ}
    (enough : 128*c*L ≤ (2:ℝ)^l*(radius A ε)^2) (u : ℕ) :
    (law E).real (continued (rule ε c L) (l+u)) ≤ 8/((2:ℝ)^u)^2 := by
  let r := radius A ε
  have rr : 0<r := lt_of_lt_of_le (by positivity : 0<ε/2) (saddle_le_radius A he)
  have hL' : 0<L := by linarith
  have cs : 0<(c:ℝ) := by exact_mod_cast hc
  have k : 0<(2:ℝ)^l := by positivity
  have v : 1≤(2:ℝ)^u := one_le_pow₀ (by norm_num)
  have big : 128*c*L ≤ (2:ℝ)^(l+u)*r^2 := enough.trans (by
    rw [pow_add]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right k.le v) (sq_nonneg r))
  have wh : 3*width c L (l+u)+r/2 ≤ r := by
    have sq : width c L (l+u)^2 ≤ r^2/64 := by
      rw [width_sq hL'.le]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith
    nlinarith [sq_nonneg (width c L (l+u)-r/6),width_pos hc hL' (l+u)]
  have sub : continued (rule ε c L) (l+u) ⊆ bad (rule ε c L) A (l+u) (r/2) := by
    intro ω h no
    exact h ((stop_at ..).mpr (pass_of_radius A _ he (width_pos hc hL' _) no wh))
  have prob := (measureReal_mono (μ:=law E) sub).trans (bad_tail ε hc L E (l+u) (by positivity : 0≤r/2))
  let x := (2:ℝ)^(l+u)*(r/2)^2/(2*c)
  have base : 128*c ≤ (2:ℝ)^l*r^2 := (le_mul_of_one_le_right (by positivity) hL).trans enough
  have xlo : 2*(2:ℝ)^u ≤ x := by
    dsimp [x]; apply (le_div_iff₀ (by positivity)).mpr
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_right base (by positivity : 0≤(2:ℝ)^u),
      mul_nonneg cs.le (by positivity : 0≤(2:ℝ)^u)]
  have xp : 0≤x := by dsimp [x]; positivity
  have ege : ((2:ℝ)^u)^2 ≤ exp x := by
    have S := mul_self_le_mul_self (by positivity) xlo
    nlinarith [quadratic_le_exp_of_nonneg xp]
  have tail : 8*exp (-x) ≤ 8/((2:ℝ)^u)^2 := by
    rw [exp_neg,←div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ege
  apply prob.trans
  rwa [show -((2:ℝ)^(l+u))*(r/2)^2/(2*c) = -x by dsimp [x]; ring]

private theorem half_sum (J : ℕ) : ∑ u ∈ Finset.range J, (1/2:ℝ)^u ≤ 2 := by
  have calcSum : ∑ u ∈ Finset.range J, (1/2:ℝ)^u = 2-2*(1/2:ℝ)^J := by
    induction J with
    | zero => norm_num
    | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [calcSum]; linarith [show 0 ≤ (1/2:ℝ)^J by positivity]

/-- Geometric summation of every extension beyond a sufficient reference epoch. -/
theorem expected_at_epoch {ε L : ℝ} {c : ℝ≥0} {A : Fin 2→Fin 2→ℝ}
    (E : CellLaws A c) (hc : 0<c) (he : 0<ε) (hL : 1≤L) {l J : ℕ}
    (enough : 128*c*L ≤ (2:ℝ)^l*(radius A ε)^2)
    (last : ∀ ω, stops (rule ε c L) (time J) ω) :
    expected (rule ε c L) E ≤ ENNReal.ofReal (17*(time l:ℝ)) := by
  let P := rule ε c L
  have tail u : (time (l+u):ℝ≥0∞)*law E (continued P (l+u)) ≤
      ENNReal.ofReal ((time l:ℝ)*8*(1/2:ℝ)^u) := by
    have p := continuation_tail E hc he hL enough u
    rw [←ENNReal.ofReal_toReal (measure_ne_top (law E) _)]
    have hcast : (time (l+u):ℝ≥0∞) = ENNReal.ofReal (time (l+u):ℝ) := by simp
    rw [hcast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ)≤time (l+u))).trans_eq
    simp [time,pow_add,div_pow]; field_simp; ring
  apply (expected_charges P E last l).trans
  apply (add_le_add_left (Finset.sum_le_sum (fun u _ => tail u)) _).trans
  rw [←ENNReal.ofReal_sum_of_nonneg (fun u _ => by positivity)]
  have tc : (time l:ℝ≥0∞) = ENNReal.ofReal (time l:ℝ) := by simp
  rw [tc,←ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))]
  apply ENNReal.ofReal_le_ofReal
  rw [←Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (half_sum J) (by positivity : 0≤(time l:ℝ)*8)]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Dyadic

