import MatrixGames.EquilibriumCertificates.DyadicStoppingCost
import MatrixGames.EquilibriumCertificates.ConfidenceSchedule
import MatrixGames.EquilibriumCertificates.CompetitiveCost

/-! # Adapting to an unknown payoff scale with two actions per player

The test schedule depends only on the noise proxy, the target error, and the
confidence level. The expected stopping cost at the true matrix depends on
its common-answer radius. Comparing it to the radius lower bound gives the
iterated logarithm in the competitive ratio.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Dyadic
open MeasureTheory ProbabilityTheory Real Set CommonAnswer ConfidenceSchedule
open scoped ENNReal NNReal BigOperators
noncomputable section

private theorem dyadic_round (x : ℝ) : ∃ l : ℕ, x≤(2:ℝ)^l ∧ (2:ℝ)^l ≤ max 1 (2*x) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt x
  have two : N < 2^N := Nat.lt_two_pow_self
  have ex : ∃ j : ℕ, x≤(2:ℝ)^j := ⟨N,hN.le.trans (by exact_mod_cast two.le)⟩
  let l := Nat.find ex
  refine ⟨l,Nat.find_spec ex,?_⟩
  cases hl : l with
  | zero => simp
  | succ k =>
    have klt : k<l := by omega
    have small := lt_of_not_ge (Nat.find_min ex klt)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right small.le (by norm_num : (0:ℝ)≤2)).trans
      (by rw [mul_comm x 2]; exact le_max_right _ _)

/-- The same rule achieves a radius-dependent expected query bound on every
permitted product observation law. -/
theorem expected_radius {ε Λ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hΛ : 1≤Λ)
    {J : ℕ} (cap : 128*((c:ℝ)/ε^2)*Λ ≤ (2:ℝ)^J)
    {A : Fin 2 → Fin 2 → ℝ} (E : CellLaws A c) :
    expected (rule ε c Λ) E ≤ ENNReal.ofReal (68*(1+256*c*Λ/(radius A ε)^2)) := by
  let r := radius A ε
  have rr : 0<r := lt_of_lt_of_le (by positivity : 0<ε/2) (saddle_le_radius A he)
  obtain ⟨l,enough,small⟩ := dyadic_round (128*c*Λ/r^2)
  have n := expected_at_epoch E hc he hΛ ((div_le_iff₀ (sq_pos_of_pos rr)).mp enough) (terminal he hc (by linarith : 0<Λ) cap)
  refine n.trans (ENNReal.ofReal_le_ofReal ?_)
  have rich : (2:ℝ)^l ≤ 1+256*c*Λ/r^2 := small.trans
    (max_le (le_add_of_nonneg_right (by positivity)) (by
      rw [show 2*(128*(c:ℝ)*Λ/r^2)=256*c*Λ/r^2 by ring]; linarith))
  change 17*(time l:ℝ) ≤ 68*(1+256*c*Λ/r^2)
  simp only [time,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith

private theorem log_confidence_ge_one {δ : ℝ} (hδ : 0<δ) (small : δ≤1/10) :
    1≤log (1/δ) := by
  apply (le_log_iff_exp_le (by positivity)).2
  apply (le_div_iff₀ hδ).2
  nlinarith [mul_le_mul_of_nonneg_right exp_one_lt_d9.le hδ.le]

/-- A fully specified procedure, independent of the matrix and the observation
laws. The certificate selector and every stop are measurable. -/
def adaptiveRule (c : ℝ≥0) (ε δ : ℝ) : Rule 2 2 :=
  rule ε c (penalty ((c:ℝ)/ε^2) (log (1/δ)))

theorem adaptiveRule_correct {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε)
    (hδ : 0<δ) (small : δ≤1/10) : globallyCorrect (adaptiveRule c ε δ) c ε δ := by
  let b := (c:ℝ)/ε^2
  let L := log (1/δ)
  have hL : 1≤L := log_confidence_ge_one hδ small
  let J := stages b L
  have Λpos : 0 < penalty b L := lt_of_lt_of_le zero_lt_one (one_le_penalty b hL)
  apply correct he hc Λpos (terminal_size (by dsimp [b]; positivity : 0≤b) hL)
  change (J+1:ℝ)*(8*exp (-(L+log (8*((J:ℝ)+1))))) ≤ δ
  have hx : 0 < 8*((J:ℝ)+1) := by positivity
  rw [neg_add_rev,exp_add,exp_neg,exp_log hx,exp_neg,exp_log (by positivity : 0<1/δ)]
  simp
  field_simp
  apply (div_le_iff₀ (by positivity)).mpr; ring_nf; rfl

/-- Competitive upper bound for a single matrix-independent rule. -/
theorem adaptiveRule_competitive {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε)
    (hδ : 0<δ) (small : δ≤1/10) :
    ruleRatio (adaptiveRule c ε δ) c ε δ ≤ ENNReal.ofReal ((905216*extractionConstant)*
      (1+log (2+log (2+(c:ℝ)/ε^2))/log (1/δ))) := by
  let b := (c:ℝ)/ε^2
  let L := log (1/δ)
  let Λ := penalty b L
  have hb : 0≤b := by dsimp [b]; positivity
  have hL : 1≤L := log_confidence_ge_one hδ small
  have hp : 1≤Λ := one_le_penalty b hL
  have lp : L≤Λ := by
    dsimp only [Λ,penalty]; have nn : 1≤8*((stages b L:ℝ)+1) := by
      linarith [Nat.cast_nonneg (α:=ℝ) (stages b L)]
    linarith [log_nonneg nn]
  have Lpos : 0<L := by linarith
  have scale := penalty_bound hb hL
  let g := log (2+log (2+b))
  have w1 : 1≤Λ/L := (le_div_iff₀ Lpos).mpr (by simpa using lp)
  have wu : Λ/L ≤ 13*(1+g/L) := by
    apply (div_le_iff₀ Lpos).mpr
    convert scale using 1; dsimp [g,Λ]; field_simp
  apply iSup_le
  intro A
  apply ENNReal.div_le_of_le_mul
  apply iSup_le
  intro E
  let r := radius A ε
  have rr : 0<r := lt_of_lt_of_le (by positivity : 0<ε/2) (saddle_le_radius A he)
  have cost := expected_radius hc he hp (terminal_size hb hL) E
  have lower := pointwise_radius_lower A hc he hδ small
  let t := (c:ℝ)/(4*r^2)
  have tz : 0≤t := by dsimp [t]; positivity
  have ll : ENNReal.ofReal (1+L*t) ≤ ENNReal.ofReal extractionConstant * pointwise A c ε δ := by
    rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg Lpos.le tz),ENNReal.ofReal_one,
      ENNReal.ofReal_mul Lpos.le]; exact lower
  have ar : 68*(1+256*(c:ℝ)*Λ/r^2) ≤ (69632*(Λ/L))*(1+L*t) := by
    have exactPart : (69632*(Λ/L))*(L*t) = 68*(256*(c:ℝ)*Λ/r^2) := by
      dsimp [t]; field_simp; ring
    rw [mul_add,mul_one,mul_add,mul_one,exactPart]
    linarith
  have v : 69632*(Λ/L) ≤ 905216*(1+g/L) := by linarith
  refine cost.trans ((ENNReal.ofReal_le_ofReal ar).trans ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0≤69632*(Λ/L))]
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal v) ll).trans_eq
  rw [←mul_assoc,←ENNReal.ofReal_mul (by linarith : 0≤905216*(1+g/L))]
  congr 2
  ring

/-- The upper half of the exact order of the price of adaptation in a
two-by-two game, for every positive accuracy and every confidence error at
most one tenth. -/
theorem competitive_upper {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε)
    (hδ : 0<δ) (small : δ≤1/10) :
    competitive 2 2 c ε δ ≤ ENNReal.ofReal ((905216*extractionConstant)*
      (1+log (2+log (2+(c:ℝ)/ε^2))/log (1/δ))) :=
  (competitive_le (adaptiveRule_correct hc he hδ small)).trans (adaptiveRule_competitive hc he hδ small)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Dyadic

