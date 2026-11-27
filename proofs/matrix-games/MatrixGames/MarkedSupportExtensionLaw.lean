import MatrixGames.SaddleUniquenessGeometry
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact probability that a saddle on a prescribed core survives the addition
of any number of independent rows and columns. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GameUniqueness.SupportLaw

variable {I J U V : Type*} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def pad {R S : Type*} (w : R → ℝ) : R ⊕ S → ℝ := Sum.elim w (fun _ => 0)

theorem isStrategy_pad {w : I → ℝ} (hw : IsStrategy w) :
    IsStrategy (pad (S := U) w) :=
  ⟨(by rintro (i | i); exact hw.1 i; exact le_rfl),
    by simpa [pad, Fintype.sum_sum_type] using hw.2⟩

def board (A : I → J → ℝ) (a : U → J → ℝ) (b : V → I → ℝ) (d : U → V → ℝ) :
    I ⊕ U → J ⊕ V → ℝ
  | .inl i, .inl j => A i j
  | .inl i, .inr v => b v i
  | .inr u, .inl j => a u j
  | .inr u, .inr v => d u v

/-- No cross-block entry appears in the extension test: both strategies give
zero weight to the corresponding new actions. -/
theorem extension_iff {A : I → J → ℝ} {p : I → ℝ} {q : J → ℝ} {v : ℝ}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q)
    (a : U → J → ℝ) (b : V → I → ℝ) (d : U → V → ℝ) :
    (RowOptimalAt (board A a b d) v (pad p) ∧ ColOptimalAt (board A a b d) v (pad q)) ↔
    ((∀ u, ∑ j, a u j * q j ≤ v) ∧ (∀ t, v ≤ ∑ i, p i * b t i)) := by
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨fun u => by simpa [rowPay, board, pad, Fintype.sum_sum_type] using hc.2 (.inr u),
      fun t => by simpa [colPay, board, pad, Fintype.sum_sum_type] using hr.2 (.inr t)⟩
  · rintro ⟨ha,hb⟩
    refine ⟨⟨isStrategy_pad hp.1, ?_⟩, ⟨isStrategy_pad hq.1, ?_⟩⟩
    · intro j
      cases j with
      | inl j => simpa [colPay, board, pad, Fintype.sum_sum_type] using hp.2 j
      | inr j => simpa [colPay, board, pad, Fintype.sum_sum_type] using hb j
    · intro i
      cases i with
      | inl i => simpa [rowPay, board, pad, Fintype.sum_sum_type] using hq.2 i
      | inr i => simpa [rowPay, board, pad, Fintype.sum_sum_type] using ha i

/-- Under a genuine independent block product measure the probability of
preserving the fixed equilibrium is exactly the external passing powers.
Each fresh row/column can itself have any coordinate law; choose finite iid
product laws for the matrix game. The unused cross-block may be arbitrary. -/
theorem extension_probability
    (rows : Measure (J → ℝ)) (cols : Measure (I → ℝ))
    [IsProbabilityMeasure rows] [IsProbabilityMeasure cols]
    {A : I → J → ℝ} {p : I → ℝ} {q : J → ℝ} {v : ℝ}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q)
    (d : ((U → J → ℝ) × (V → I → ℝ)) → U → V → ℝ) :
    ((Measure.pi (fun _ : U => rows)).prod (Measure.pi (fun _ : V => cols)))
      {z | RowOptimalAt (board A z.1 z.2 (d z)) v (pad p) ∧
        ColOptimalAt (board A z.1 z.2 (d z)) v (pad q)} =
      rows {a | ∑ j, a j * q j ≤ v} ^ Fintype.card U *
      cols {b | v ≤ ∑ i, p i * b i} ^ Fintype.card V := by
  let rowPass : Set (J → ℝ) := {a | ∑ j, a j * q j ≤ v}
  let colPass : Set (I → ℝ) := {b | v ≤ ∑ i, p i * b i}
  have heq : {z : (U → J → ℝ) × (V → I → ℝ) |
      RowOptimalAt (board A z.1 z.2 (d z)) v (pad p) ∧
      ColOptimalAt (board A z.1 z.2 (d z)) v (pad q)} =
      (univ.pi fun _ : U => rowPass) ×ˢ (univ.pi fun _ : V => colPass) := by
    ext z
    change (RowOptimalAt _ _ _ ∧ ColOptimalAt _ _ _) ↔ _
    rw [extension_iff hp hq]
    simp [mem_pi, rowPass, colPass]
  rw [heq, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp [rowPass, colPass]

/-- Integrate over the random supported core. On any measurable mark event
whose core strategies are optimal, the fixed-label joint mass equals the
core law weighted by both powers of the fresh-action passing probabilities. -/
theorem marked_extension_probability {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (rows : Measure (J → ℝ)) (cols : Measure (I → ℝ))
    [IsProbabilityMeasure rows] [IsProbabilityMeasure cols]
    (A : Θ → I → J → ℝ) (p : Θ → I → ℝ) (q : Θ → J → ℝ) (val : Θ → ℝ)
    (mp : Measurable p) (mq : Measurable q) (mv : Measurable val)
    (E : Set Θ) (me : MeasurableSet E)
    (hp : ∀ θ ∈ E, RowOptimalAt (A θ) (val θ) (p θ))
    (hq : ∀ θ ∈ E, ColOptimalAt (A θ) (val θ) (q θ))
    (d : Θ × ((U → J → ℝ) × (V → I → ℝ)) → U → V → ℝ) :
    (μ.prod ((Measure.pi (fun _ : U => rows)).prod (Measure.pi (fun _ : V => cols))))
      {w | w.1 ∈ E ∧
        RowOptimalAt (board (A w.1) w.2.1 w.2.2 (d w)) (val w.1) (pad (p w.1)) ∧
        ColOptimalAt (board (A w.1) w.2.1 w.2.2 (d w)) (val w.1) (pad (q w.1))} =
      ∫⁻ θ in E, rows {a | ∑ j, a j * q θ j ≤ val θ} ^ Fintype.card U *
        cols {b | val θ ≤ ∑ i, p θ i * b i} ^ Fintype.card V ∂μ := by
  classical
  let Ext := (U → J → ℝ) × (V → I → ℝ)
  let evt : Set (Θ × Ext) := {w | w.1 ∈ E ∧
    RowOptimalAt (board (A w.1) w.2.1 w.2.2 (d w)) (val w.1) (pad (p w.1)) ∧
    ColOptimalAt (board (A w.1) w.2.1 w.2.2 (d w)) (val w.1) (pad (q w.1))}
  have he : evt = {w : Θ × Ext | w.1 ∈ E ∧
      (∀ u, ∑ j, w.2.1 u j * q w.1 j ≤ val w.1) ∧
      (∀ t, val w.1 ≤ ∑ i, p w.1 i * w.2.2 t i)} := by
    ext w
    by_cases h : w.1 ∈ E
    · simp only [evt, mem_setOf_eq, h, true_and]
      exact extension_iff (hp _ h) (hq _ h) _ _ _
    · simp [evt,h]
  have hm : MeasurableSet evt := by
    rw [he]
    refine (measurable_fst me).inter (MeasurableSet.inter ?_ ?_)
    · change MeasurableSet {w : Θ × Ext | ∀ u, ∑ j, w.2.1 u j * q w.1 j ≤ val w.1}
      simp only [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro u
      apply measurableSet_le _ (mv.comp measurable_fst)
      exact Finset.measurable_sum _ (fun j _ =>
        (((measurable_pi_apply j).comp ((measurable_pi_apply u).comp
          (measurable_fst.comp measurable_snd))).mul
          ((measurable_pi_apply j).comp (mq.comp measurable_fst))))
    · change MeasurableSet {w : Θ × Ext | ∀ t, val w.1 ≤ ∑ i, p w.1 i * w.2.2 t i}
      simp only [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro t
      apply measurableSet_le (mv.comp measurable_fst)
      exact Finset.measurable_sum _ (fun i _ =>
        (((measurable_pi_apply i).comp (mp.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp ((measurable_pi_apply t).comp
          (measurable_snd.comp measurable_snd)))))
  rw [Measure.prod_apply hm, ← lintegral_indicator me]
  apply lintegral_congr
  intro θ
  by_cases h : θ ∈ E
  · rw [Set.indicator_of_mem h]
    convert extension_probability rows cols (hp θ h) (hq θ h) (fun z => d (θ,z)) using 2
    ext z
    simp [evt,h]
    rfl
  · rw [Set.indicator_of_not_mem h]
    have hh : Prod.mk θ ⁻¹' evt = ∅ := by ext z; simp [evt,h]
    simp only [hh, measure_empty]

/-- Count two labelled supports of the same size. A sample belongs to precisely
one label event because its row and column supports are functions. Equal
per-label mass is the exchangeability input, and may include a mark event. -/
theorem count_support_labels {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Sr : Ω → Finset I) (Sc : Ω → Finset J) (E : Set Ω) (k : ℕ) (mass : ℝ≥0∞)
    (hm : ∀ (a : Finset I) (b : Finset J), MeasurableSet {x | x ∈ E ∧ Sr x = a ∧ Sc x = b})
    (heq : ∀ (a : Finset I) (b : Finset J), a.card = k → b.card = k →
      μ {x | x ∈ E ∧ Sr x = a ∧ Sc x = b} = mass) :
    μ {x | x ∈ E ∧ (Sr x).card = k ∧ (Sc x).card = k} =
      (Fintype.card I).choose k * (Fintype.card J).choose k * mass := by
  classical
  let L := (Finset.univ : Finset I).powersetCard k
  let M := (Finset.univ : Finset J).powersetCard k
  let B := fun ab : L × M =>
    {x : Ω | x ∈ E ∧ Sr x = ab.1.1 ∧ Sc x = ab.2.1}
  have hU : {x | x ∈ E ∧ (Sr x).card = k ∧ (Sc x).card = k} = ⋃ ab, B ab := by
    ext x
    constructor
    · rintro ⟨hx,hr,hc⟩
      apply mem_iUnion.mpr
      exact ⟨(⟨Sr x, by simp [L,hr]⟩, ⟨Sc x, by simp [M,hc]⟩), hx,rfl,rfl⟩
    · rintro hx
      obtain ⟨ab,hy,hr,hc⟩ := mem_iUnion.mp hx
      exact ⟨hy, hr ▸ (Finset.mem_powersetCard.mp ab.1.2).2,
        hc ▸ (Finset.mem_powersetCard.mp ab.2.2).2⟩
  have hdis (i j : L × M) (hne : i ≠ j) : Disjoint (B i) (B j) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨_,hr,hc⟩ ⟨_,hr',hc'⟩
    exact hne (Prod.ext (Subtype.ext (hr.symm.trans hr')) (Subtype.ext (hc.symm.trans hc')))
  rw [hU, measure_iUnion hdis (fun ab => hm _ _), tsum_fintype]
  have hl (ab : L × M) : μ (B ab) = mass :=
    heq _ _ (Finset.mem_powersetCard.mp ab.1.2).2 (Finset.mem_powersetCard.mp ab.2.2).2
  simp [hl,L,M,Finset.card_powersetCard]

/-- Cell exchangeability of independent identically distributed entries,
applied here to separate relabellings of rows and columns. -/
theorem iid_label_invariance (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (σ : Equiv.Perm I) (τ : Equiv.Perm J) :
    MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : I × J => ℝ) (σ.prodCongr τ))
      (Measure.pi (fun _ : I × J => ν)) (Measure.pi (fun _ : I × J => ν)) :=
  measurePreserving_piCongrLeft (fun _ : I × J => ν) (σ.prodCongr τ)

end GameUniqueness.SupportLaw
