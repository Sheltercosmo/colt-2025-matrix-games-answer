import MatrixGames.EquilibriumCertificates.GaussianVarianceMixture
import Mathlib.MeasureTheory.Integral.Pi

/-! # Evidence from adaptively interleaved Gaussian channels

A rule may stop or select a different channel after every observation. The
observed centered increments enter its history. Independent unit normal
innovations give the exact conditional law used in the recursion. -/

namespace MatrixGames.EquilibriumCertificates
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional evaluation at the reference law. The next sum on channel `i`
is Gaussian with the current sum as mean and variance one. The rule sees
the observed increment and the identity of the queried channel. -/
def interleavedGaussianPayoff
    (rule : List (ι × ℝ) → Option ι)
    (payoff : (ι → ℕ) → (ι → ℝ) → ℝ≥0∞) :
    ℕ → List (ι × ℝ) → (ι → ℕ) → (ι → ℝ) → ℝ≥0∞
  | 0, _, n, z => payoff n z
  | fuel+1, hist, n, z =>
    match rule hist with
    | none => payoff n z
    | some i =>
       ∫⁻ y, interleavedGaussianPayoff rule payoff fuel ((i,y-z i)::hist)
          (Function.update n i (n i + 1)) (Function.update z i y) ∂gaussianReal (z i) 1

private def term (h : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  channelPotential h n z + (13*(n:ℝ) + h)

private theorem potential_update (h : ℝ) (n : ι → ℕ) (z : ι → ℝ) (i : ι) (y : ℝ) :
    (∑ j, term h (Function.update n i (n i+1) j) (Function.update z i y j))
    = term h (n i+1) y + ∑ j ∈ Finset.univ.erase i, term h (n j) (z j) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne hji]

omit [DecidableEq ι] in
private theorem terminalBound (h : ℝ) (hh : 0 < h) (n : ι → ℕ) (z : ι → ℝ) :
    (∑ i, term h (n i) (z i)) ≤
    4*h*Real.log (∏ i, spikeSlabEvidence h (n i) (z i)) +
      14*(∑ i, (n i : ℝ)) + (Fintype.card ι : ℝ)*h := by
  rw [Real.log_prod _ _ (fun i _ => (spikeSlab_pos h hh _ _).ne')]
  calc
    _ ≤ ∑ i, (4*h*Real.log (spikeSlabEvidence h (n i) (z i)) + 14*(n i : ℝ) + h) := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (charge_le_spikeSlab h hh _ _)
      unfold term stoppedEvidenceCharge channelPotential
      have : 0 ≤ (z i)^4/(3*(n i:ℝ)) := by positivity
      linarith
    _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]

private theorem interleaved_aux (h : ℝ) (hh : 0 < h) (rule : List (ι × ℝ) → Option ι)
    (fuel : ℕ) (hist : List (ι × ℝ)) (n : ι → ℕ) (z : ι → ℝ)
    (empty : ∀ i, n i = 0 → z i = 0) :
    ENNReal.ofReal (∑ i, term h (n i) (z i)) ≤ interleavedGaussianPayoff rule
      (fun n z => ENNReal.ofReal (4*h*Real.log (∏ i, spikeSlabEvidence h (n i) (z i)) +
        14*(∑ i, (n i : ℝ)) + (Fintype.card ι : ℝ)*h)) fuel hist n z := by
  induction fuel generalizing hist n z with
  | zero => exact ENNReal.ofReal_le_ofReal (terminalBound h hh n z)
  | succ fuel ih =>
    unfold interleavedGaussianPayoff
    cases rule hist with
    | none => exact ENNReal.ofReal_le_ofReal (terminalBound h hh n z)
    | some i =>
      let C := ∑ j ∈ Finset.univ.erase i, term h (n j) (z j)
      have single : channelPotential h (n i) (z i) - 13 ≤
          ∫ x, channelPotential h ((n i:ℝ)+1) x ∂gaussianReal (z i) 1 := by
        rcases Nat.eq_zero_or_pos (n i) with hi | hi
        · simpa [hi,empty i hi] using gaussianChannel_firstStep h
        · exact gaussianChannel_oneStep _ _ _ hh.le (by exact_mod_cast hi)
      have hi : Integrable (fun x => term h (n i+1) x + C) (gaussianReal (z i) 1) :=
        ((integrable_channelPotential _ _ _).add (integrable_const _)).add (integrable_const C)
      have step : (∑ j, term h (n j) (z j)) ≤
          ∫ x, (term h (n i+1) x + C) ∂gaussianReal (z i) 1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        change C + term h (n i) (z i) ≤ _
        unfold term
        have ii : Integrable (fun x => channelPotential h (n i + 1 : ℕ) x + (13*(n i + 1 : ℕ) + h))
            (gaussianReal (z i) 1) :=
          (integrable_channelPotential _ _ _).add (integrable_const _)
        rw [integral_add ii (integrable_const C),
            integral_add (integrable_channelPotential _ _ _) (integrable_const _)]
        simp only [integral_const, measureReal_univ_eq_one, one_smul, Nat.cast_add, Nat.cast_one]
        linarith
      refine ((ENNReal.ofReal_le_ofReal step).trans (ofReal_integral_le_positivePart hi)).trans ?_
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (term h (n i+1) y + C) ≤ _
      dsimp only [C]
      rw [← potential_update h n z i y]
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        simp at hj
      · simp [Function.update_of_ne e] at hj ⊢
        exact empty j hj

/-- The expected signed log penalty of the product evidence is at most
`(7/2) E[total queries]/h` for any globally bounded interleaved experiment.
The inequality is arranged as one nonnegative integral. -/
theorem interleaved_spikeSlab_logEvidence (h : ℝ) (hh : 0 < h)
    (fuel : ℕ) (rule : List (ι × ℝ) → Option ι) :
    ENNReal.ofReal ((Fintype.card ι : ℝ)*h) ≤ interleavedGaussianPayoff rule
      (fun n z => ENNReal.ofReal (4*h*Real.log (∏ i, spikeSlabEvidence h (n i) (z i)) +
        14*(∑ i, (n i : ℝ)) + (Fintype.card ι : ℝ)*h))
      fuel [] (fun _ => 0) (fun _ => 0) := by
  simpa [term,channelPotential] using
    interleaved_aux h hh rule fuel [] (fun _ => 0) (fun _ => 0) (by simp)
/-- Likelihood at the actual (possibly data-selected) action and increment record. -/
def recordLikelihood (shift : ι → ℝ) : List (ι × ℝ) → ℝ
  | [] => 1
  | (i,x)::xs => Real.exp (shift i*x - (shift i)^2/2) * recordLikelihood shift xs

def recordCount : List (ι × ℝ) → ι → ℕ
  | [] => fun _ => 0
  | (i,_)::xs => Function.update (recordCount xs) i (recordCount xs i+1)

def recordSum : List (ι × ℝ) → ι → ℝ
  | [] => fun _ => 0
  | (i,x)::xs => Function.update (recordSum xs) i (recordSum xs i+x)

/-- Exact per-channel sufficient-statistic factorization on every realized finite
transcript, without an assumption on how the actions were selected. -/
theorem recordLikelihood_factorizes (shift : ι → ℝ) (xs : List (ι × ℝ)) :
    recordLikelihood shift xs =
      ∏ i, Real.exp (shift i * recordSum xs i - (recordCount xs i : ℝ) * (shift i)^2/2) := by
  induction xs with
  | nil => simp [recordLikelihood, recordCount, recordSum]
  | cons hd xs ih =>
    obtain ⟨i,x⟩ := hd
    rw [recordLikelihood, ih]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ (fun j => Real.exp (shift j * recordSum ((i,x)::xs) j -
          (recordCount ((i,x)::xs) j : ℝ) * (shift j)^2/2)) (Finset.mem_univ i)]
    simp only [recordCount, recordSum, Function.update_self, Nat.cast_add, Nat.cast_one]
    rw [mul_left_comm, ← Real.exp_add]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    · congr 1
      ring

/-- Independent arbitrary probability priors on the channel shifts turn the
full-record integrated likelihood into a product of one-dimensional integrals. -/
theorem integrated_recordLikelihood (prior : Measure ℝ) [IsProbabilityMeasure prior]
    (xs : List (ι × ℝ)) :
    (∫ θ, recordLikelihood θ xs ∂Measure.pi (fun _ : ι => prior)) =
      ∏ i, ∫ a : ℝ, Real.exp (a * recordSum xs i - (recordCount xs i : ℝ)*a^2/2) ∂prior := by
  letI : MeasureSpace ℝ := ⟨prior⟩
  haveI : IsProbabilityMeasure (volume : Measure ℝ) := inferInstanceAs (IsProbabilityMeasure prior)
  simp_rw [recordLikelihood_factorizes]
  exact integral_fintype_prod_eq_prod ι
    (fun i (a : ℝ) => Real.exp (a * recordSum xs i - (recordCount xs i : ℝ)*a^2/2))
end
end MatrixGames.EquilibriumCertificates
