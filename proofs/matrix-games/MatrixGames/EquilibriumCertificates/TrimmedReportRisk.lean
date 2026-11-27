import MatrixGames.EquilibriumCertificates.GaussianExtractionEvent
import MatrixGames.EquilibriumCertificates.RetainedPosteriorRisk
import MatrixGames.EquilibriumCertificates.ScoreTrimming

/-! # Posterior error from a heavy side of the actual reported pair -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set Real
open MatrixGames.EquilibriumCertificates
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}

/-- The inverse-square mass remaining after discarding a possible heavy strategy
coordinate and those coordinates already well observed in this same record. -/
def retainedMass (b N Z r L : ℝ) := b - (1/r^2 + N/(L/500) + Z/(L/500)^2)

def posteriorRiskFloor (h L b N Z r : ℝ) :=
  1-exp (-(exp (-L/20)*shiftIntervalConstant/h * retainedMass b N Z r L))

/-- A direct lower bound for the posterior failure probability, up to the
one shared-baseline tail. Counts, squared scores and evidence all belong to
the same record; the designated strategy may depend arbitrarily on it. -/
theorem trimmed_row_report_risk (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m)
    (hp : IsStrategy x.1) (hq : IsStrategy x.2) (xs : List (Fin n × ℝ))
    {b N Z r h L : ℝ} (hr : 0<r) (hh : 0<h) (hL : 0<L)
    (mass : b ≤ rowMarginMass A ε x)
    (margin : ∀ i, x.1 i<1 → r*(1-x.1 i) ≤ rowSlack A ε x.1 x.2 i)
    (scale : 1≤h*r^2) (counts : ∑ i, (recordCount xs i:ℝ) ≤ N)
    (energy : ∑ i, (recordSum xs i)^2 ≤ Z)
    (evidence : ∀ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i) ≤ exp (L/50)) :
    posteriorRiskFloor h L b N Z r ≤
      (recordPosterior h xs).real {θ | ¬Good (shiftRows A θ) ε x.1 x.2} +
      (recordPosterior h xs).real {θ | r < ∑ i, x.1 i*θ i} := by
  classical
  let I := Finset.univ.filter fun i => x.1 i<1
  let d := fun i => rowSlack A ε x.1 x.2 i / (1-x.1 i)
  let J := I.filter fun i => x.1 i ≤ 1/2 ∧ (recordCount xs i:ℝ)*(d i)^2 ≤ L/500 ∧
    |recordSum xs i| * d i ≤ L/500
  have ht : 0<L/500 := by positivity
  have di i (hi : i∈I) : r ≤ d i :=
    (le_div_iff₀ (sub_pos.mpr (Finset.mem_filter.mp hi).2)).2 (margin i (Finset.mem_filter.mp hi).2)
  have mg : rowMarginMass A ε x = ∑ i ∈ I, 1/(d i)^2 := by
    rw [rowMarginMass,show I=Finset.univ.filter fun i => x.1 i<1 from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : x.1 i<1 <;> simp [hi,d,div_pow]
  have trim := trim_inverse_square_mass hp I d (fun i => (recordCount xs i:ℝ)) (recordSum xs)
    hr ht di (by intro i; positivity)
  have retained : retainedMass b N Z r L ≤ ∑ i ∈ J, 1/(d i)^2 := by
    rw [mg] at mass
    change _ ≤ (∑ i ∈ J, 1/(d i)^2) + _ + _ + _ at trim
    unfold retainedMass
    linarith [div_le_div_of_nonneg_right counts ht.le,div_le_div_of_nonneg_right energy (sq_nonneg (L/500))]
  have hpost := retained_record_invalidation A ε x.1 hq xs J d hr hh hL.le
    (fun i hi => by
      have hiI := (Finset.mem_filter.mp hi).1
      have le := di i hiI
      have dk : d i * (1-x.1 i) = rowSlack A ε x.1 x.2 i := by
        unfold d; field_simp [(sub_pos.mpr (Finset.mem_filter.mp hiI).2).ne']
      exact ⟨le,by nlinarith [mul_nonneg (hr.trans_le le).le (hp.1 i)]⟩)
    (fun i hi => scale.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le
      (di i (Finset.mem_filter.mp hi).1) 2) hh.le))
    (fun i hi => (Finset.mem_filter.mp hi).2.2.1)
    (fun i hi => (Finset.mem_filter.mp hi).2.2.2) (fun i _ => evidence i)
  apply le_trans _ hpost
  unfold posteriorRiskFloor
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_left retained (div_nonneg (mul_nonneg (exp_pos _).le shiftIntervalConstant_pos.le) hh.le)

def shiftColumns (A : Fin n → Fin m → ℝ) (θ : Fin m → ℝ) (i : Fin n) (j : Fin m) := A i j - θ j

theorem dual_rowSlack (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m) (j : Fin m) :
    rowSlack (dual A) ε x.2 x.1 j = colSlack A ε x.1 x.2 j := by
  have h k : rowPay (dual A) x.1 k = -colPay A x.1 k := by
    simp [rowPay,colPay,dual,neg_mul,mul_comm]
  have hu : baseline (dual A) x.2 x.1 = -baseline A x.1 x.2 := by
    unfold baseline
    simp_rw [h,mul_neg,Finset.sum_neg_distrib,mul_comm (x.2 _) (colPay A x.1 _)]
    rw [expectedPay_comm]
  rw [rowSlack,colSlack,h,hu]; ring

/-- Exact column version, evaluating the true posterior of negative column
shifts on the original game and its original returned strategy pair. -/
theorem trimmed_col_report_risk (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m)
    (hp : IsStrategy x.1) (hq : IsStrategy x.2) (xs : List (Fin m × ℝ))
    {b N Z r h L : ℝ} (hr : 0<r) (hh : 0<h) (hL : 0<L)
    (mass : b ≤ colMarginMass A ε x)
    (margin : ∀ j, x.2 j<1 → r*(1-x.2 j) ≤ colSlack A ε x.1 x.2 j)
    (scale : 1≤h*r^2) (counts : ∑ j, (recordCount xs j:ℝ) ≤ N)
    (energy : ∑ j, (recordSum xs j)^2 ≤ Z)
    (evidence : ∀ j, spikeSlabEvidence h (recordCount xs j) (recordSum xs j) ≤ exp (L/50)) :
    posteriorRiskFloor h L b N Z r ≤
      (recordPosterior h xs).real {θ | ¬Good (shiftColumns A θ) ε x.1 x.2} +
      (recordPosterior h xs).real {θ | r < ∑ j, x.2 j*θ j} := by
  have eq (θ : Fin m → ℝ) : shiftRows (dual A) θ = dual (shiftColumns A θ) := by
    funext j i; unfold shiftRows dual shiftColumns; ring
  have same (θ : Fin m → ℝ) :
      Good (shiftRows (dual A) θ) ε x.2 x.1 ↔ Good (shiftColumns A θ) ε x.1 x.2 := by
    rw [eq]; constructor
    · intro hg; simpa only [dual_dual] using good_dual hg
    · exact good_dual
  have h := trimmed_row_report_risk (dual A) ε (x.2,x.1) hq hp xs hr hh hL
    (b:=b) (by simpa only [rowMarginMass,dual_rowSlack,colMarginMass] using mass)
    (fun j hj => (margin j hj).trans_eq (dual_rowSlack A ε x j).symm)
    scale counts energy evidence
  simpa only [same] using h

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
