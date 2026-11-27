import MatrixGames.AtomlessGeneralPosition
import MatrixGames.GameValueSignRankIdentity
import MatrixGames.ValueMomentTailCriterion
import MatrixGames.AtomlessnessOfGameValue
import MatrixGames.OptimalFaceMeasurability
import MatrixGames.SymmetricEndpointMoments

/-! Assertions about the same finite iid matrix game. Flat arrays in
the uniqueness assertion and arrays of columns in the value assertions are
the two product-space presentations identified by `iidColumns_flatten` and
`iidColumns_transpose`. Each conclusion carries only the hypotheses it uses. -/
namespace GameUniqueness
open MeasureTheory Set
open scoped BigOperators ENNReal Classical

structure FiniteGameTheory (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 2 ≤ n) : Prop where
  uniqueness :
    (∀ᵐ z ∂Measure.pi (fun _ : Fin n × Fin n => μ),
      ∃ v : ℝ, BothUniqueAt (fun i j => z (i,j)) v) ↔ NoAtoms μ
  measurable_failure : MeasurableSet (badBoards n)
  atomless_value : NoAtoms (Measure.map (boardValue (by omega : 0 < n)) (iidColumns μ n)) ↔ NoAtoms μ
  pure_saddle_atom : ∀ a : ℝ, μ {a} * μ (Iic a)^(n-1) * μ (Ici a)^(n-1) ≤
    iidColumns μ n {b | boardValue (by omega : 0 < n) b = a}
  atom_obstruction : ∀ a : ℝ, μ ({a} : Set ℝ) ^ (3*n-2) ≤
    (Measure.pi fun _ : Fin n × Fin n => μ) (badBoards n)
  endpoint : Integrable (fun x : ℝ => x^2) μ →
    let f := fun b => |boardValue (by omega : 0 < n) b|^(2*n)
    Integrable f (iidColumns μ n) ∧
    ∫ b, f b ∂(iidColumns μ n) ≤ 2 * (n * (∫ x, x^2 ∂μ))^n
  symmetric_endpoint : MeasurePreserving (fun x : ℝ => -x) μ μ →
    Integrable (fun x : ℝ => x^2) μ →
    let f := fun b => |boardValue (by omega : 0 < n) b|^(2*n)
    Integrable f (iidColumns μ n) ∧
    ∫ b, f b ∂(iidColumns μ n) ≤ 2*((n * ∫ x : ℝ, x^2 ∂μ)/2)^n
  band_law : MeasurePreserving (fun x : ℝ => -x) μ μ → ∀ t : ℝ,
    (2 : ℝ≥0∞)^n * iidColumns μ n {b | max (boardValue (by omega : 0 < n) b) 0 ≤ t} =
      ∑ s : Fin n → Bool, iidColumns μ n ((BandLaw.bandDistance (by omega) s) ⁻¹' Iic t)
  rank_law : MeasurePreserving (fun x : ℝ => -x) μ μ →
    (2 : ℝ≥0∞)^n * ((2 : ℝ≥0∞)^n * iidColumns μ n {b | boardValue (by omega : 0 < n) b = 0}) =
      ∫⁻ b, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        (if RankGame.oddDefect b I J then (4 : ℝ≥0∞) else 0) ∂(iidColumns μ n)

/-- The finite-size theory, before any limit is taken. -/
theorem iid_finite_game_theory (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) : FiniteGameTheory μ n hn where
  uniqueness := iid_ae_unique_iff_noAtoms μ hn
  measurable_failure := measurableSet_badBoards n
  atomless_value := AtomlessValue.iid_value_law_noAtoms_iff μ (by omega)
  pure_saddle_atom := AtomlessValue.iid_value_atom_lower μ (by omega)
  atom_obstruction a := iid_cross_lower μ a hn
  endpoint := iid_absolute_endpoint_moment μ (by omega)
  symmetric_endpoint sym := SymmetricEndpoint.symmetric_endpoint μ sym (by omega)
  band_law sym := BandLaw.iid_positive_value_bandDistance_cdf μ sym (by omega)
  rank_law sym := RankGame.iid_tie_rank_parity μ sym (by omega)

/-- For iid square games, atomlessness of the *observed value law* already
characterizes almost sure uniqueness of both complete strategy vectors. -/
theorem ae_unique_iff_atomless_value (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) :
    (∀ᵐ z ∂Measure.pi (fun _ : Fin n × Fin n => μ),
      ∃ v : ℝ, BothUniqueAt (fun i j => z (i,j)) v) ↔
    NoAtoms (Measure.map (boardValue (by omega : 0 < n)) (iidColumns μ n)) := by
  have H := iid_finite_game_theory μ hn
  exact H.uniqueness.trans H.atomless_value.symm

end GameUniqueness
