import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem
import MatrixGames.EquilibriumCertificates.TypicalGaussianBoardLowerBound

/-! Independent checks of the model used by the pointwise certificate theorem.
Run from `proofs/matrix-games` with `lake env lean ../../review/ModelSemantics.lean`. -/

open MeasureTheory ProbabilityTheory
open GameUniqueness GameUniqueness.EquilibriumCertificates
open GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open scoped BigOperators ENNReal NNReal

namespace ModelSemantics
variable {n m : ℕ}

/- All and only the specified families of cell marginals are admissible. -/
example (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ν : Cell n m → Measure ℝ) :
    (∃ E : CellLaws A c, E.marginal = ν) ↔
      (∀ a, IsProbabilityMeasure (ν a)) ∧
      (∀ a, (∫ z, z ∂ν a) = A a.1 a.2) ∧
      (∀ a, HasSubgaussianMGF (fun z => z - A a.1 a.2) c (ν a)) := by
  constructor
  · rintro ⟨E, rfl⟩
    exact ⟨E.probability, E.mean, E.proxy⟩
  · rintro ⟨prob, mean, proxy⟩
    exact ⟨⟨ν, prob, mean, proxy⟩, rfl⟩

example (A : Fin n → Fin m → ℝ) (c : ℝ≥0) :
    ∃ E : CellLaws A c, ∀ a, E.marginal a = Measure.dirac (A a.1 a.2) :=
  ⟨noiseless A c, fun _ => rfl⟩

example (A : Fin n → Fin m → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ E : CellLaws A ⟨η^2, sq_nonneg η⟩,
      ∀ a, E.marginal a = gaussianReal (A a.1 a.2) ⟨η^2, sq_nonneg η⟩ :=
  ⟨physicalGaussianCells A η hη, physicalGaussianCells_marginal A η hη⟩

example {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    iIndepFun (fun (i : Option (ℕ × (Fin n × Fin m))) (ω : Tape n m) => ω i) (law E) :=
  independent_coordinates E

/- A report is checked against both unilateral gains, including equality. -/
example (z : ℝ) (p : Fin n → ℝ) (q : Fin m → ℝ) (hp : IsStrategy p)
    (hq : IsStrategy q) {ε : ℝ} (hε : 0 ≤ ε) : Good (fun _ _ => z) ε p q := by
  have row (i : Fin n) : rowPay (fun _ _ => z) q i = z := by
    simp [rowPay, ← Finset.mul_sum, hq.2]
  have col (j : Fin m) : colPay (fun _ _ => z) p j = z := by
    simp [colPay, ← Finset.sum_mul, hp.2]
  have base : baseline (fun _ _ => z) p q = z := by
    simp [baseline, row, ← Finset.sum_mul, hp.2]
  exact ⟨hp, hq, fun i => by simpa [row, base] using hε,
    fun j => by simpa [col, base] using hε⟩

example (A : Fin n → Fin m → ℝ) (ε : ℝ) (p : Fin n → ℝ) (q : Fin m → ℝ)
    (h : ∑ i, p i ≠ 1) : ¬ Good A ε p q := fun valid => h valid.1.2

private def firstAction : Fin 2 → ℝ := ![1, 0]
private def oneUnitGain : Fin 2 → Fin 2 → ℝ := ![![0,0], ![1,1]]
example : Good oneUnitGain 1 firstAction firstAction ∧
    ¬ Good oneUnitGain (1/2) firstAction firstAction := by
  norm_num [Good, IsStrategy, baseline, rowPay, colPay, firstAction, oneUnitGain,
    Fin.sum_univ_two, Fin.forall_fin_two]

/- Equal seeds and equal observations before t give identical histories at t,
even when every part of both tapes from t onwards is replaced. -/
private theorem same_past (P : Rule n m) (ω ω' : Tape n m) (seed : ω none = ω' none)
    (t : ℕ) (past : ∀ k < t, ∀ a : Cell n m, ω (some (k,a)) = ω' (some (k,a))) :
    history P ω t = history P ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun k hk => past k (Nat.lt_succ_of_lt hk))
    simp only [history, prev, seed, past t (Nat.lt_succ_self t)]

example (P : Rule n m) (ω ω' : Tape n m) (seed : ω none = ω' none) (t : ℕ)
    (past : ∀ k < t, ∀ a : Cell n m, ω (some (k,a)) = ω' (some (k,a))) :
    stops P t ω ↔ stops P t ω' := by
  simp only [stops, atStage, seed, same_past P ω ω' seed t past]

example (P : Rule n m) (ω : Tape n m) (h : stops P 0 ω) : count P ω = 0 := by
  simpa using count_eq_firstStop P ω (T := 0) ⟨h, fun j => Fin.elim0 j⟩

example (P : Rule n m) (ω : Tape n m) (h : ∀ t, ¬ stops P t ω) : count P ω = ⊤ := by
  classical
  simp only [count, h, not_false_eq_true, implies_true, if_true]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/- Expand the risk events, optimization order and expected query count. -/
example (P : Rule n m) (c : ℝ≥0) (ε δ : ℝ) :
    globallyCorrect P c ε δ ↔
      ∀ (B : Fin n → Fin m → ℝ) (E : CellLaws B c),
        (∀ᵐ ω ∂law E, ∃ t, P.halt t (atStage P ω t) = true) ∧
        (law E) {ω | ∃ t, (stops P t ω ∧ ∀ j : Fin t, ¬ stops P j ω) ∧
          ¬ Good B ε (P.advice t (atStage P ω t)).1 (P.advice t (atStage P ω t)).2}
          ≤ ENNReal.ofReal δ := Iff.rfl

example (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) :
    pointwise A c ε δ =
      ⨅ P : {P : Rule n m // globallyCorrect P c ε δ},
        ⨆ E : CellLaws A c, ∫⁻ ω, count P.1 ω ∂law E := rfl

end ModelSemantics
