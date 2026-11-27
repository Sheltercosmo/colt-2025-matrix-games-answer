import MatrixGames.EquilibriumCertificates.CappedLikelihoodComparison
import MatrixGames.EquilibriumCertificates.SharpAlternativeCover

/-! # Sharp finite-horizon lower bound for any adaptive rule

The first answer is recovered at the cap. The complete capped query counts
then determine a design in the closed simplex. A single finite alternative
menu covers every such report and design, independently of the rule. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set MatrixGames.EquilibriumCertificates SharpAlternatives
open _root_.EquilibriumCertificates
open scoped BigOperators ENNReal
noncomputable section
variable {n m : ℕ}

private theorem counts_total {I : Type*} [Fintype I] [DecidableEq I] (xs : List (I × ℝ)) :
    ∑ i, recordCount xs i = xs.length := by
  induction xs with
  | nil => simp [recordCount]
  | cons hd xs ih =>
    obtain ⟨j,v⟩ := hd
    have eq (i : I) : recordCount ((j,v)::xs) i = recordCount xs i + if i=j then 1 else 0 := by
      by_cases e : i=j
      · subst i; simp [recordCount]
      · simp [recordCount,e,Function.update_of_ne]
    simp only [eq,Finset.sum_add_distrib,ih]
    simp

private def empiricalDesign (xs : List (Cell n m × ℝ)) (t : ℕ) (i : Cell n m) :=
  (recordCount xs i : ℝ)/t

private theorem empirical_strategy (P : Rule n m) (A : Fin n → Fin m → ℝ) {t : ℕ}
    (ht : 0<t) (h : Past) : IsStrategy (empiricalDesign (gaussianRecord P A id t h) t) := by
  have len (k : ℕ) (h : Past) : (gaussianRecord P A id k h).length = k := by
    induction k generalizing h with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _)
  refine ⟨fun i => by unfold empiricalDesign; positivity,?_⟩
  unfold empiricalDesign
  rw [←Finset.sum_div,←Nat.cast_sum,counts_total,len,div_self (by positivity : (t:ℝ)≠0)]

private theorem empirical_drift (A B : Fin n → Fin m → ℝ) (xs : List (Cell n m × ℝ))
    {t : ℕ} (ht : 0<t) : recordDrift (shiftOf A B) xs = (t:ℝ)*info A B (empiricalDesign xs t) 1 := by
  unfold recordDrift shiftOf info gaussianInformation displacementEnergy empiricalDesign
  simp only [one_pow,mul_one,Function.uncurry_apply_pair]
  rw [←Finset.sum_div,mul_div_assoc',Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  dsimp only [Function.uncurry]
  field_simp [show (t:ℝ)≠0 by positivity]

theorem unit_early_probability [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ)
    {ε g z : ℝ} (hg : 0<g) (hgz : g<z) (hz : ENNReal.ofReal z < designCharacteristic A ε 1) :
    ∃ N : ℕ, ∀ (δ : ℝ) (P : Rule n m), globallyCorrect P 1 ε δ → ∀ t : ℕ, 0<t →
      ∀ s a : ℝ, 0≤a →
      law (gaussianCells A) {ω | ∃ u, u≤t ∧ firstStop P u ω} ≤
      ENNReal.ofReal δ + N*(ENNReal.ofReal (exp ((t:ℝ)/g+s))*ENNReal.ofReal δ +
        ENNReal.ofReal (exp (a^2*((t:ℝ)/g)-a*s))) := by
  classical
  obtain ⟨S,cover⟩ := finite_alternative_cover A (by norm_num : (0:ℝ)<1) hg hgz hz
  refine ⟨S.card,?_⟩
  intro δ P correct t ht s a ha
  let U (B : Fin n → Fin m → ℝ) : Set (Tape n m) := {ω | let h := atStage P ω t
    let x := cappedReport P (0,0) t h
    seenStop P (t+1) h ∧ ¬Good B ε x.1 x.2 ∧
      recordDrift (shiftOf A B) (gaussianRecord P A id t h) ≤ (t:ℝ)/g}
  have inc : {ω | ∃ u, u≤t ∧ firstStop P u ω} ⊆ error P A ε ∪ ⋃ B ∈ S, U B := by
    rintro ω ⟨k,hk,first⟩
    by_cases good : Good A ε (P.advice k (atStage P ω k)).1 (P.advice k (atStage P ω k)).2
    · right
      let h := atStage P ω t
      obtain ⟨B,b,bad,cost⟩ := cover _ good _ (empirical_strategy P A ht h)
      refine mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨b,?_⟩⟩
      refine ⟨(cappedReturn_iff P ω t).mpr ⟨k,hk,first⟩,?_,?_⟩
      · simpa only [cappedReport_firstStop P (0,0) ω first hk] using bad
      · rw [empirical_drift A B _ ht]
        exact (mul_le_mul_of_nonneg_left cost.le (Nat.cast_nonneg t)).trans_eq (by ring)
    · exact Or.inl ⟨k,first,good⟩
  let each := ENNReal.ofReal (exp ((t:ℝ)/g+s))*ENNReal.ofReal δ +
    ENNReal.ofReal (exp (a^2*((t:ℝ)/g)-a*s))
  refine (measure_mono inc).trans ((measure_union_le _ _).trans
    (add_le_add (correct A (gaussianCells A)).2 ((measure_biUnion_finset_le S U).trans ?_)))
  calc
    _ ≤ ∑ _B ∈ S, each := Finset.sum_le_sum (fun B _ => cheap_invalid_return correct A B t _ s a ha)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,each]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
