import MatrixGames.OptimalFaceRestriction

/-! Strict negative value in a rectangular iid game with arbitrary atoms
is bounded by the exact atomless Cover count. -/
namespace GameUniqueness.OptimalFaceSigns
open Set MeasureTheory RectangularBand
open scoped BigOperators ENNReal Classical

private def toFlat {m n : ℕ} (b : Board m n) : Fin m × Fin n → ℝ := fun t => b t.2 t.1

private theorem preserving_flat (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    MeasurePreserving toFlat (iid μ m n) (Measure.pi fun _ : Fin m × Fin n => μ) := by
  have hm : Measurable (@toFlat m n) := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : toFlat ⁻¹' univ.pi s = univ.pi (fun j => univ.pi (fun i => s (i,j))) := by
    ext z
    simp only [mem_preimage,mem_pi,mem_univ,forall_true_left,toFlat]
    constructor
    · exact fun h j i => h (i,j)
    · exact fun h ⟨i,j⟩ => h j i
  rw [e]
  simp only [iid,Measure.pi_pi,Fintype.prod_prod_type]
  rw [Finset.prod_comm]

/-- Strictly negative value upper bound, valid regardless of atoms and
without moments. The strict inequality is essential, including at n=1. -/
theorem rectangular_strict_negative (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Iio 0) ≤
      (2 * ∑ k ∈ Finset.range n, ((m+n-1).choose k:ℝ)) / ((2:ℝ)^m * 2^n) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let G : Set (Fin m × Fin n → ℝ) := ⋃ (q : Fin n → ℝ) (_ : ∀ j, 0 < q j),
    ⋂ i : Fin m, {b | rowPay (fun i j => b (i,j)) q i < 0}
  have ho : IsOpen G := by
    apply isOpen_iUnion
    intro q
    apply isOpen_iUnion
    intro hq
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt _ continuous_const
    unfold rowPay
    fun_prop
  have e : toFlat ⁻¹' G = (RectangularBand.boardValue hm hn) ⁻¹' Iio 0 := by
    ext b
    obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hm hn b
    simpa [G,toFlat] using (negative_iff_strict_vector hp hq).symm
  have exact_mass (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      (iid ν m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Iio 0) =
      (Measure.pi fun _ : Fin m × Fin n => ν).real G := by
    rw [←e,measureReal_def,(preserving_flat ν m n).measure_preimage ho.measurableSet.nullMeasurableSet]
    rfl
  rw [exact_mass]
  apply SmoothedTightWitness.open_iid_bound μ sym G ho (by positivity)
  intro ν _ _ hs
  rw [←exact_mass ν]
  have h := congrArg ENNReal.toReal (RectangularCover.iid_negative_cover ν hs hm hn)
  rw [ENNReal.toReal_natCast] at h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at h
  apply (le_div_iff₀ (by positivity)).mpr
  change ((iid ν m n) _).toReal * ((2:ℝ)^m*2^n) ≤ _
  rw [←h]
  exact le_of_eq (by ring)

/-- For the permitted symmetric law concentrated at zero the nonpositive
value event has probability one, even on very tall rectangular boards. -/
theorem zero_board_value {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    RectangularBand.boardValue hm hn (0 : Board m n) = 0 := by
  obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hm hn (0 : Board m n)
  have h₁ := hp.2 (⟨0,hn⟩ : Fin n)
  have h₂ := hq.2 (⟨0,hm⟩ : Fin m)
  simp [rowPay,colPay] at h₁ h₂
  exact le_antisymm h₁ h₂

end GameUniqueness.OptimalFaceSigns
