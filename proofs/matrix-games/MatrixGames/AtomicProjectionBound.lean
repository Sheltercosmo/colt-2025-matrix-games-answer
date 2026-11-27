import MatrixGames.VertexCertificateProbability

/-! The scalar law's total atomic mass controls a point of every independent
linear projection, even when the remaining mass is singular continuous. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

def atomSet (μ : Measure ℝ) : Set ℝ := {x | 0 < μ {x}}

noncomputable def atomMass (μ : Measure ℝ) : ℝ≥0∞ := μ (atomSet μ)

theorem atomSet_countable (μ : Measure ℝ) [SFinite μ] : (atomSet μ).Countable := by
  exact Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id

theorem atomMass_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : atomMass μ ≤ 1 :=
  prob_le_one

theorem diffuse_hit_null (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (q : Fin (n+1) → ℝ) (v : ℝ) (i : Fin (n+1)) (hi : q i ≠ 0) :
    (Measure.pi fun _ : Fin (n+1) => μ)
      {r | rowDot r q = v ∧ r i ∉ atomSet μ} = 0 := by
  let b := fun d : Fin n → ℝ => ∑ j, d j * q (i.succAbove j)
  let E : Set ((Fin n → ℝ) × ℝ) := {z | z.2 * q i + b z.1 = v ∧ z.2 ∉ atomSet μ}
  have hm : MeasurableSet E := by
    apply MeasurableSet.inter _ ((atomSet_countable μ).measurableSet.compl.preimage measurable_snd)
    apply measurableSet_eq_fun _ measurable_const
    dsimp [b]
    fun_prop
  have hzero : ((Measure.pi fun _ : Fin n => μ).prod μ) E = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply fresh_test_le _ _ hm
    intro d
    let t := (v-b d)/q i
    have subset : Prod.mk d ⁻¹' E ⊆ {t} ∩ (atomSet μ)ᶜ := by
      intro x hx
      change x * q i + b d = v ∧ x ∉ atomSet μ at hx
      exact ⟨(eq_div_iff hi).mpr (by linarith [hx.1]),hx.2⟩
    apply (measure_mono subset).trans
    by_cases ht : t ∈ atomSet μ
    · have hdis : ({t} ∩ (atomSet μ)ᶜ : Set ℝ) = ∅ := by
        ext x
        simp only [mem_inter_iff,mem_singleton_iff,mem_compl_iff,mem_empty_iff_false,iff_false]
        rintro ⟨rfl,hn⟩
        exact hn ht
      simp [hdis]
    · exact (measure_mono inter_subset_left).trans (le_of_not_gt ht)
  let f := fun r : Fin (n+1) → ℝ => (fun j : Fin n => r (i.succAbove j), r i)
  have heq : {r | rowDot r q = v ∧ r i ∉ atomSet μ} = f ⁻¹' E := by
    ext r
    change ((∑ j, r j * q j) = v ∧ _) ↔ (r i * q i + ∑ j, r (i.succAbove j) * q (i.succAbove j) = v ∧ _)
    rw [Fin.sum_univ_succAbove (fun j => r j * q j) i]
  rw [heq,(iid_delete_chart μ i).measure_preimage hm.nullMeasurableSet]
  exact hzero

/-- A point of a scalar projection can receive mass only when every coordinate
with nonzero coefficient lands in the countable atom set. The set of specified
nonzero coefficients can be any subset of the active coordinates. -/
theorem rowDot_atom_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (q : Fin (n+1) → ℝ) (v : ℝ) (J : Finset (Fin (n+1))) (hJ : ∀ i ∈ J, q i ≠ 0) :
    (Measure.pi fun _ : Fin (n+1) => μ) {r | rowDot r q = v} ≤ (atomMass μ)^J.card := by
  classical
  let ν := Measure.pi fun _ : Fin (n+1) => μ
  let S := fun i => if i ∈ J then atomSet μ else Set.univ
  have hcoord : ∀ i ∈ J, ∀ᵐ r ∂ν, rowDot r q = v → r i ∈ atomSet μ := by
    intro i hi
    rw [ae_iff]
    simpa only [_root_.not_imp] using diffuse_hit_null μ q v i (hJ i hi)
  have hle : ν {r | rowDot r q = v} ≤ ν (Set.univ.pi S) := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr fun i : J => hcoord i i.2] with r hr
    intro hv i _
    by_cases hi : i ∈ J
    · simpa [S,hi] using hr ⟨i,hi⟩ hv
    · simp [S,hi]
  apply hle.trans_eq
  rw [show ν (Set.univ.pi S) = ∏ i, μ (S i) from Measure.pi_pi _ _]
  simp only [S,apply_ite μ,measure_univ]
  rw [← Finset.prod_filter]
  simp [atomMass]

/-- Public strategy interface used in the deletion argument. -/
theorem strategy_point_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (q : Fin (n+1) → ℝ) (v : ℝ) :
    (Measure.pi fun _ : Fin (n+1) => μ) {r | rowDot r q = v} ≤ (atomMass μ)^(support q).card :=
  rowDot_atom_le μ q v (support q) (fun _ hi => ne_of_gt (Finset.mem_filter.mp hi).2)

end GameUniqueness.AtomicBridge
