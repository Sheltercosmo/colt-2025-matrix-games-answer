import MatrixGames.EquilibriumCertificates.AdaptiveContrastBlocks

/-! # Measuring a selected mixed-strategy payoff -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set BlockContrast Augmentation
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m a : ℕ} [NeZero a]

private theorem sum_padded {k N : ℕ} (le : k≤N) (f : Fin k → ℝ) :
    (∑ i : Fin N, if h : i.val<k then f ⟨i.val,h⟩ else 0) = ∑ i, f i := by
  induction N with
  | zero =>
    have eq : k=0 := by omega
    subst k; simp
  | succ N ih =>
    by_cases eq : k=N+1
    · subst k; simp
    · have kn : k≤N := by omega
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc,Fin.val_last,dif_neg (by omega : ¬N<k),add_zero]
      exact ih kn

@[irreducible] private def paddedWeight {K : ℕ} (p : Fin a → ℝ) (c : Fin a → ℕ) (i : Fin K) : ℝ :=
  if h : i.val<length c then sampleWeight p c ((Fintype.equivFin (Slots c)).symm ⟨i.val,h⟩) else 0

omit [NeZero a] in
private theorem measurable_padded {K : ℕ} (i : Fin K) : Measurable
    (fun z : (Fin a → ℝ) × (Fin a → ℕ) => paddedWeight z.1 z.2 i) := by
  apply measurable_from_prod_countable; intro c
  change Measurable (fun x : Fin a → ℝ => paddedWeight x c i)
  by_cases h : i.val<length c
  · simp only [paddedWeight,dif_pos h,sampleWeight]; exact (measurable_pi_apply _).div_const _
  · simp only [paddedWeight,dif_neg h]; exact measurable_const

private def blockCells (s : ℝ) (p : Past → Fin a → ℝ) (arm : Past → Fin a → Cell n m)
    (h : Past) (i : Fin (capacity s a)) := arm h (scheduledRow (allocation s (p h)) i)

private def blockWeights (s : ℝ) (p : Past → Fin a → ℝ) (h : Past) (i : Fin (capacity s a)) :=
  paddedWeight (p h) (allocation s (p h)) i

private theorem measurable_blockCells (s : ℝ) (p : Past → Fin a → ℝ) (mp : Measurable p)
    (arm : Past → Fin a → Cell n m) (ma : Measurable arm) : Measurable (blockCells s p arm) := by
  refine measurable_pi_lambda (blockCells s p arm) fun i => ?_
  have ev : Measurable (fun z : (Fin a → Cell n m) × Fin a => z.1 z.2) :=
    measurable_from_prod_countable fun j => (measurable_pi_apply j : Measurable (fun v : Fin a → Cell n m => v j))
  have ic : Measurable (fun c : Fin a → ℕ => scheduledRow c i) := measurable_of_countable _
  have co : Measurable (fun h : Past => scheduledRow (allocation s (p h)) i) :=
    ic.comp ((measurable_allocation (n:=a) s).comp mp)
  exact ev.comp (ma.prodMk co)

set_option maxHeartbeats 1000000 in
omit [NeZero a] in
private theorem measurable_blockWeights (s : ℝ) (p : Past → Fin a → ℝ) (mp : Measurable p) :
    Measurable (blockWeights s p) := by
  refine measurable_pi_lambda (blockWeights s p) fun i => ?_
  have ma : Measurable (fun h : Past => allocation s (p h)) := (measurable_allocation (n:=a) s).comp mp
  let F : Past → (Fin a → ℝ) × (Fin a → ℕ) := fun h => (p h,allocation s (p h))
  have mF : Measurable F := mp.prodMk ma
  change Measurable ((fun z : (Fin a → ℝ) × (Fin a → ℕ) => paddedWeight z.1 z.2 i) ∘ F)
  exact (measurable_padded (a:=a) (K:=capacity s a) i).comp mF

def mixedActionBatch (s : ℝ) (p : Past → Fin a → ℝ) (mp : Measurable p)
    (arm : Past → Fin a → Cell n m) (ma : Measurable arm) : LinearBatch n m (capacity s a) :=
  ⟨blockCells s p arm,blockWeights s p,measurable_blockCells s p mp arm ma,measurable_blockWeights s p mp⟩

private theorem mixed_target (s : ℝ) (hs : 0<s) (p : Fin a → ℝ) (valid : IsStrategy p)
    (T : Fin a → ℝ) :
    (∑ i : Fin (capacity s a), paddedWeight p (allocation s p) i * T (scheduledRow (allocation s p) i)) =
      ∑ j, p j*T j := by
  let c := allocation s p
  let f (i : Fin (length c)) := let u := (Fintype.equivFin (Slots c)).symm i; sampleWeight p c u*T u.1
  have h (i : Fin (capacity s a)) : paddedWeight p c i * T (scheduledRow c i) =
      if hi : i.val<length c then f ⟨i.val,hi⟩ else 0 := by
    by_cases hi : i.val<length c
    · simp only [paddedWeight,scheduledRow,dif_pos hi,f]
    · simp only [paddedWeight,scheduledRow,dif_neg hi,zero_mul]
  change (∑ i : Fin (capacity s a), paddedWeight p c i * T (scheduledRow c i)) = _
  simp_rw [h]
  rw [sum_padded (allocation_le_capacity hs valid),←Equiv.sum_comp (Fintype.equivFin (Slots c))]
  simpa [f] using slot_weights hs valid T

omit [NeZero a] in
private theorem mixed_variance (s : ℝ) (hs : 0<s) (p : Fin a → ℝ) (valid : IsStrategy p) :
    (∑ i : Fin (capacity s a),(paddedWeight p (allocation s p) i)^2) ≤ 1/s := by
  let c := allocation s p
  let f (i : Fin (length c)) := (sampleWeight p c ((Fintype.equivFin (Slots c)).symm i))^2
  have h (i : Fin (capacity s a)) : (paddedWeight p c i)^2 =
      if hi : i.val<length c then f ⟨i.val,hi⟩ else 0 := by
    by_cases hi : i.val<length c <;> simp [paddedWeight,f,hi]
  change (∑ i : Fin (capacity s a), (paddedWeight p c i)^2) ≤ _
  simp_rw [h]
  rw [sum_padded (allocation_le_capacity hs valid),←Equiv.sum_comp (Fintype.equivFin (Slots c))]
  simpa [f] using (sample_square p c).le.trans (allocation_variance hs valid)

/-- With one deterministic block of at most ⌈s⌉+a actual pulls a
history-selected portfolio of a actions has conditional sub-Gaussian
proxy at most c/s. This applies equally to a pure row against q and to
a pure column against p. -/
theorem mixed_action_tail {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c)
    (P : Rule n m) {s d : ℝ} (hs : 0<s) (hd : 0<d) (H : ℕ)
    (p : Past → Fin a → ℝ) (mp : Measurable p) (valid : ∀ h,IsStrategy (p h))
    (arm : Past → Fin a → Cell n m) (ma : Measurable arm)
    (runs : ∀ i : Fin (capacity s a),∀ h, P.cell (H+i.val) h=(mixedActionBatch s p mp arm ma).cell (pastPrefix H h) i)
    (S : Set Past) (mS : MeasurableSet S) :
    law E {ω | let h := atStage P ω H; h∈S ∧
      d < |(mixedActionBatch s p mp arm ma).readout H (atStage P ω (H+capacity s a)) -
        ∑ j,p h j*A (arm h j).1 (arm h j).2|} ≤
          law E ((fun ω => atStage P ω H) ⁻¹' S)*ENNReal.ofReal (2*exp (-d^2*s/(2*c))) := by
  let b := mixedActionBatch s p mp arm ma
  let v : ℝ≥0 := ⟨c/s,by positivity⟩
  have vp : 0<v := by change (0:ℝ)<c/s; positivity
  have bound h : ∑ i,sqNN (b.weight h i)*c ≤ v := by
    change ((∑ i,sqNN (b.weight h i)*c:ℝ≥0):ℝ) ≤ _
    push_cast
    change (∑ i : Fin (capacity s a), (paddedWeight (p h) (allocation s (p h)) i)^2*(c:ℝ)) ≤ (c:ℝ)/s
    rw [←Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (mixed_variance s hs _ (valid h)) c.2).trans_eq (by change 1/s*(c:ℝ)=(c:ℝ)/s; ring)
  have score h : b.score A h = ∑ j,p h j*A (arm h j).1 (arm h j).2 := mixed_target s hs _ (valid h) (fun j => A (arm h j).1 (arm h j).2)
  have H' := operational_batch_tail P b E H runs vp bound hd S mS
  have div : -d^2/(2*(v:ℝ)) = -d^2*s/(2*c) := by change -d^2/(2*((c:ℝ)/s))=_; field_simp
  simpa only [score,div] using H'

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

