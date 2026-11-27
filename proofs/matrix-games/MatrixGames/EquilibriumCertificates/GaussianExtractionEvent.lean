import MatrixGames.EquilibriumCertificates.GaussianRiskTransfer
import Mathlib.Data.Complex.ExponentialBounds

/-! # One stopped Gaussian record with bounded footprint and robust margins -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}

private theorem missed_mark_probability (k : ℕ) (hk : 5≤k) :
    (1-5/(k:ℝ))^k ≤ 1/100 := by
  have h : (5:ℝ)≤k := by exact_mod_cast hk
  have hp : 0<(k:ℝ) := by linarith
  have ha : 0≤1-5/(k:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr h)
  have hb : 1-5/(k:ℝ) ≤ exp (-(5/(k:ℝ))) := by linarith [add_one_le_exp (-(5/(k:ℝ)))]
  apply (pow_le_pow_left₀ ha hb k).trans
  rw [←exp_nat_mul,show (k:ℝ)*(-(5/(k:ℝ))) = -5 by field_simp; ring,exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hg : (13/5:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have pow := pow_le_pow_left₀ (by norm_num) hg 5
  rw [←exp_nat_mul] at pow
  norm_num at pow
  linarith

/-- Sampling five expected marked cells per threshold gives the numerical
footprint estimate uniformly over the law at the target. -/
theorem footprint_probability_bound [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {P : Rule n m} {ε δ : ℝ} {c : ℝ≥0} {A : Fin n → Fin m → ℝ}
    (hc : globallyCorrect P c ε δ) (hδ : 0≤δ) (hmax : δ≤1/10) (E : CellLaws A c)
    {T : ℝ} (hT : expected P E ≤ ENNReal.ofReal T) (hT0 : 0≤T)
    (k : ℕ) (hk : 5≤k) (hK : 10000*T≤k) :
    (law E).real (stoppedWith P fun x => k ≤ (exposedCells x).card) < 204/1000 := by
  let ρ := 5/(k:ℝ)
  have kn : (5:ℝ)≤k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := by linarith
  have pos : 0≤ρ := by dsimp [ρ]; positivity
  have le1 : ρ≤1 := (div_le_one kp).mpr kn
  have rho : ENNReal.ofReal ρ≤1 := (ENNReal.ofReal_le_ofReal le1).trans_eq (by norm_num)
  have hh := large_footprint_probability hc E k (ENNReal.ofReal ρ) rho
  have hb := hh.trans (mul_le_mul_left' (add_le_add_left (mul_le_mul_left' hT _) _) _)
  have hr := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (pow_le_one₀ (zero_le _) tsub_le_self)
    ENNReal.one_ne_top, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le rho ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul] at hr
  simp only [ENNReal.toReal_ofReal hδ,ENNReal.toReal_ofReal hT0, ENNReal.toReal_ofReal pos,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, ←measureReal_def] at hr
  have budget : ρ*T ≤ 5/10000 := by
    change 5/(k:ℝ)*T≤_
    rw [div_mul_eq_mul_div, div_le_iff₀ kp]; linarith
  have mz := (missed_mark_probability k hk)
  have prob := measureReal_nonneg (μ:=law E) (s:=stoppedWith P fun x => k ≤ (exposedCells x).card)
  change (1-(1-ρ)^k)*_ ≤ _ at hr
  nlinarith [mul_nonneg (show 0≤1/100-(1-ρ)^k by linarith) prob]

private theorem capped_late (P : Rule n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c)
    {T : ℝ} (hT : expected P E ≤ ENNReal.ofReal T) (hT0 : 0≤T)
    (t : ℕ) (ht : 0<t) (hcap : 200*T≤t) :
    (law E).real {ω | ∀ j : Fin (t+1), ¬stops P j ω} ≤ 1/200 := by
  let L := {ω : Tape n m | ∀ j : Fin (t+1), ¬stops P j ω}
  have sub : L ⊆ {ω | (t:ℝ≥0∞) ≤ count P ω} := by
    intro ω hw
    unfold count
    classical
    have he s (hs : s∈Finset.range t) : ∀ j : Fin (s+1), ¬stops P j ω :=
      fun j => hw ⟨j,by have := Finset.mem_range.mp hs; have := j.isLt; omega⟩
    calc
      (t:ℝ≥0∞) = ∑ s ∈ Finset.range t, if ∀ j : Fin (s+1), ¬stops P j ω then (1:ℝ≥0∞) else 0 := by
        rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun s hs => if_pos (he s hs))]; simp
      _ ≤ _ := ENNReal.sum_le_tsum _
  have hb := (mul_le_mul_left' (measure_mono (μ:=law E) sub) (t:ℝ≥0∞)).trans
    ((mul_meas_ge_le_lintegral (measurable_count P) _).trans hT)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hT0,←measureReal_def] at h
  change (law E).real L ≤ _
  by_contra! hn
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  nlinarith [mul_pos (sub_pos.mpr hn) ht']

def robustReport (A : Fin n → Fin m → ℝ) (ε a : ℝ) (k : ℕ) (x : Answer n m) :=
  Good A ε x.1 x.2 ∧ (exposedCells x).card<k ∧ ¬smallSlack A ε a x

/-- With probability above 0.47, one and the same first report is valid, has
small footprint, returns before the cap and has robust normalized margins. -/
theorem robust_report_probability [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {P : Rule n m} {ε δ : ℝ} (A : Fin n → Fin m → ℝ) (hc : globallyCorrect P 1 ε δ)
    (hδ : 0<δ) (hmax : δ≤1/10) {T : ℝ} (hT0 : 0≤T)
    (hT : expected P (gaussianCells A) ≤ ENNReal.ofReal T)
    (k t : ℕ) (hk : 5≤k) (hK : 10000*T≤k) (ht : 0<t) (hcap : 200*T≤t)
    {a : ℝ} (ha : 0<a) (hsize : (t:ℝ)*a^2 ≤ log (1/δ)/100000) :
    47/100 < (law (gaussianCells A)).real (returnedBy P t (robustReport A ε a k)) := by
  classical
  let E := gaussianCells A
  let μ := law E
  let G := returnedBy P t (robustReport A ε a k)
  let H := stoppedWith P fun x => k≤(exposedCells x).card
  let S := returnedBy P t (smallSlack A ε a)
  let L := {ω : Tape n m | ∀ j : Fin (t+1), ¬stops P j ω}
  let B := error P A ε
  have cover : univ ⊆ (((G ∪ H) ∪ S) ∪ L) ∪ B := by
    intro ω _
    by_cases hl : ω ∈ L
    · exact Or.inl (Or.inr hl)
    · simp only [L,mem_setOf_eq,not_forall,not_not] at hl
      obtain ⟨j,hj⟩ := hl
      have hex : ∃ s, stops P s ω := ⟨j,hj⟩
      let s := Nat.find hex
      have hs : s≤j := Nat.find_min' hex hj
      have first : firstStop P s ω := ⟨Nat.find_spec hex, fun u => Nat.find_min hex u.isLt⟩
      let x := P.advice s (atStage P ω s)
      by_cases hg : Good A ε x.1 x.2
      · by_cases hbig : k≤(exposedCells x).card
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s,first,hbig⟩)))
        · by_cases hsmall : smallSlack A ε a x
          · exact Or.inl (Or.inl (Or.inr ⟨⟨s,by omega⟩,first,hsmall⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨s,by omega⟩,first,hg,lt_of_not_ge hbig,hsmall⟩)))
      · exact Or.inr ⟨s,first,hg⟩
  have total := measureReal_mono (μ:=μ) cover (measure_ne_top _ _)
  rw [measureReal_univ_eq_one] at total
  have b : μ.real B ≤ δ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc A E).2
    simpa [measureReal_def,ENNReal.toReal_ofReal hδ.le] using hh
  have late := capped_late P E hT hT0 t ht hcap
  have large := footprint_probability_bound hc hδ.le hmax E hT hT0 k hk hK
  have small := capped_small_slack_probability P A hc hδ hmax ha t hsize
  change μ.real L ≤ _ at late
  change μ.real H < _ at large
  change μ.real S < _ at small
  change _ < μ.real G
  linarith [measureReal_union_le (μ:=μ) G H, measureReal_union_le (μ:=μ) (G∪H) S,
    measureReal_union_le (μ:=μ) ((G∪H)∪S) L, measureReal_union_le (μ:=μ) (((G∪H)∪S)∪L) B]

def rowMarginMass (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m) : ℝ :=
  ∑ i, if x.1 i < 1 then (1-x.1 i)^2/(rowSlack A ε x.1 x.2 i)^2 else 0

def colMarginMass (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m) : ℝ :=
  ∑ j, if x.2 j < 1 then (1-x.2 j)^2/(colSlack A ε x.1 x.2 j)^2 else 0

theorem measurable_rowMarginMass (A : Fin n → Fin m → ℝ) (ε : ℝ) : Measurable (rowMarginMass A ε) := by
  unfold rowMarginMass rowSlack baseline rowPay
  apply Finset.measurable_sum; intro i _
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem measurable_colMarginMass (A : Fin n → Fin m → ℝ) (ε : ℝ) : Measurable (colMarginMass A ε) := by
  unfold colMarginMass colSlack baseline rowPay colPay
  apply Finset.measurable_sum; intro i _
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

/-- A proof of robustness provides the proof fields of a strict answer.
The mixed strategies are the coordinates of the actual returned pair. -/
def strictOfRobust {A : Fin n → Fin m → ℝ} {ε a : ℝ} {k : ℕ} {x : Answer n m}
    (ha : 0<a) (hx : robustReport A ε a k x) : StrictAnswer A ε where
  p := x.1
  q := x.2
  rowStrategy := hx.1.1
  colStrategy := hx.1.2.1
  rowStrict i hi := by
    have pos : 0<(1-x.1 i)*a/100 := div_pos (mul_pos (sub_pos.mpr hi) ha) (by norm_num)
    apply pos.trans
    apply lt_of_not_ge
    intro h
    exact hx.2.2 ⟨hx.1,Or.inl ⟨i,hi,h⟩⟩
  colStrict j hj := by
    have pos : 0<(1-x.2 j)*a/100 := div_pos (mul_pos (sub_pos.mpr hj) ha) (by norm_num)
    apply pos.trans
    apply lt_of_not_ge
    intro h
    exact hx.2.2 ⟨hx.1,Or.inr ⟨j,hj,h⟩⟩

/-- Dichotomy on the same output without a measurable selection over strict
strategies. Both heavy-side events use measurable functions of the returned pair. -/
theorem affordable_or_heavy_side (P : Rule n m) (A : Fin n → Fin m → ℝ) (ε : ℝ)
    {a : ℝ} (ha : 0<a) (k t : ℕ) (b : ℝ) (μ : Measure (Tape n m)) [IsProbabilityMeasure μ]
    (hprob : 47/100 < μ.real (returnedBy P t (robustReport A ε a k))) :
    (∃ x : StrictAnswer A ε, footprint x<k ∧ precision 1 x ≤ ENNReal.ofReal (2*b)) ∨
    47/200 < μ.real (returnedBy P t fun x => robustReport A ε a k x ∧ b < rowMarginMass A ε x) ∨
    47/200 < μ.real (returnedBy P t fun x => robustReport A ε a k x ∧ b < colMarginMass A ε x) := by
  classical
  by_cases hx : ∃ x : StrictAnswer A ε, footprint x<k ∧ precision 1 x ≤ ENNReal.ofReal (2*b)
  · exact Or.inl hx
  right
  let R := returnedBy P t fun x => robustReport A ε a k x ∧ b < rowMarginMass A ε x
  let C := returnedBy P t fun x => robustReport A ε a k x ∧ b < colMarginMass A ε x
  have sub : returnedBy P t (robustReport A ε a k) ⊆ R∪C := by
    rintro ω ⟨s,hs,hx'⟩
    let x := P.advice s (atStage P ω s)
    have hxg : robustReport A ε a k x := hx'
    by_cases heavy : b < rowMarginMass A ε x
    · exact Or.inl ⟨s,hs,hxg,heavy⟩
    apply Or.inr
    refine ⟨s,hs,hxg,lt_of_not_ge ?_⟩
    intro hc
    let y := strictOfRobust ha hxg
    apply hx
    refine ⟨y,?_,?_⟩
    · rw [←exposedCells_card_strict y]; exact hxg.2.1
    · change ENNReal.ofReal (1^2*(rowMarginMass A ε x + colMarginMass A ε x)) ≤ _
      rw [one_pow,one_mul]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_of_not_gt heavy])
  have hu := (measureReal_mono (μ:=μ) sub (measure_ne_top _ _)).trans (measureReal_union_le R C)
  change _ < μ.real R ∨ _ < μ.real C
  by_cases h : 47/200 < μ.real R
  · exact Or.inl h
  · exact Or.inr (by linarith [le_of_not_gt h])

private theorem dimension_lower_real {u : ℕ} {δ T : ℝ} (hδ : 0≤δ) (hmax : δ≤1/10)
    (hT : 0≤T) (h : (u:ℝ≥0∞)*(1-2*ENNReal.ofReal δ) ≤ ENNReal.ofReal T) :
    (u:ℝ)*(1-2*δ) ≤ T := by
  have tw : 2 * ENNReal.ofReal δ ≤ 1 := by
    have hh := ENNReal.ofReal_le_ofReal (show 2*δ≤1 by linarith)
    simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] using hh
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_sub_of_le tw ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hT,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one] using hh

/-- The dimensions of the augmentation and the integer caps are controlled
by the expected budget of the same Gaussian experiment. -/
theorem gaussian_budget_dimensions [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {P : Rule n m} {A : Fin n → Fin m → ℝ} {ε δ T : ℝ}
    (hc : globallyCorrect P 1 ε δ) (hε : 0<ε) (hδ : 0≤δ) (hmax : δ≤1/10)
    (hT0 : 0≤T) (hT : expected P (gaussianCells A) ≤ ENNReal.ofReal T) :
    1≤T ∧ (n:ℝ)≤5*T/4 ∧ (m:ℝ)≤5*T/4 := by
  have hn := dimension_lower_real hδ hmax hT0 ((expected_ge_rows hc hε (gaussianCells A)).trans hT)
  have hm := dimension_lower_real hδ hmax hT0 ((expected_ge_columns hc hε (gaussianCells A)).trans hT)
  have nr : 2≤n := by simpa using (Fintype.one_lt_card (α:=Fin n))
  have nreal : (2:ℝ)≤n := by exact_mod_cast nr
  have nr' : (n:ℝ)≤5*T/4 := by nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr hmax)]
  have mr' : (m:ℝ)≤5*T/4 := by nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) (sub_nonneg.mpr hmax)]
  exact ⟨by linarith,nr',mr'⟩

def extractionScale (T δ : ℝ) := sqrt (log (1/δ)/(20100000*T))

/-- Explicit constants in the bounded-footprint, bounded-time, positive-margin
extraction, using only a finite upper bound on actual Gaussian sample count. -/
theorem explicit_robust_report [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {P : Rule n m} (A : Fin n → Fin m → ℝ) {ε δ T : ℝ}
    (hc : globallyCorrect P 1 ε δ) (hε : 0<ε) (hδ : 0<δ) (hmax : δ≤1/10)
    (hT0 : 0≤T) (hT : expected P (gaussianCells A) ≤ ENNReal.ofReal T) :
    47/100 < (law (gaussianCells A)).real
      (returnedBy P ⌈200*T⌉₊ (robustReport A ε (extractionScale T δ) ⌈10000*T⌉₊)) := by
  have h1 := (gaussian_budget_dimensions hc hε hδ.le hmax hT0 hT).1
  have hTp : 0<T := by linarith
  have hL := log_pos ((one_lt_div hδ).mpr (by linarith : δ<1))
  have ha : 0<extractionScale T δ := sqrt_pos.mpr (div_pos hL (by positivity))
  have ck := Nat.le_ceil (10000*T)
  have ct := Nat.le_ceil (200*T)
  have hk : 5≤⌈10000*T⌉₊ := by exact_mod_cast (show (5:ℝ)≤⌈10000*T⌉₊ by linarith)
  have ht : 0<⌈200*T⌉₊ := by exact_mod_cast (show (0:ℝ)<⌈200*T⌉₊ by linarith)
  apply robust_report_probability A hc hδ hmax hT0 hT _ _ hk ck ht ct ha
  have tupper := Nat.ceil_lt_add_one (show 0≤200*T by positivity)
  have h201 : (⌈200*T⌉₊:ℝ) ≤ 201*T := by linarith
  unfold extractionScale
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (201*T)*(log (1/δ)/(20100000*T)) := mul_le_mul_of_nonneg_right h201 (by positivity)
    _ = _ := by field_simp; ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
