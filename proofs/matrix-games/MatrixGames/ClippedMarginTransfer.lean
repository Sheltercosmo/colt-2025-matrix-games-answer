import MatrixGames.GaussianAuxiliaryMargin
import MatrixGames.MeasurableSaddleSelectors

/-! From the clipped-dual margin on a reference matrix to simultaneous
exclusion of all bad near-solutions on an iid, potentially heavy-tailed
matrix.  Only the reference board is subject to a spectral energy bound. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
namespace GameUniqueness.GaussianBridge
open Shape Residual

variable {J : Type*} [Fintype J]

/-- Divide a clipped dual score by the coordinate cap. The further loss from
truncating the positive row payoffs is at most their squared energy over D. -/
theorem score_to_loss {I : Type*} [Fintype I] (z y : I → ℝ)
    {b D : ℝ} (hb : 0 < b) (hD : 0 < D) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ b) :
    dot y z / b - energy z / D ≤ ∑ i, clip D (z i) := by
  simp only [dot,energy,Finset.sum_div,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hp,hb'⟩ := hy i
  have ht : y i*z i/b ≤ max (z i) 0 := by
    apply (div_le_iff₀ hb).2
    rcases le_total 0 (z i) with hz|hz
    · rw [max_eq_left hz,mul_comm (z i)]
      exact mul_le_mul_of_nonneg_right hb' hz
    · rw [max_eq_right hz,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hp hz
  rcases le_total (max (z i) 0) D with h|h
  · rw [clip,min_eq_right h]
    linarith only [ht, div_nonneg (sq_nonneg (z i)) hD.le]
  · have lo : D ≤ z i := (le_max_iff.mp h).resolve_right (not_le.mpr hD)
    rw [clip,min_eq_left h]
    rw [max_eq_left (hD.le.trans lo)] at ht
    have hh := mul_nonneg (hD.le.trans lo) (sub_nonneg.mpr lo)
    have : z i ≤ (z i)^2/D := (le_div_iff₀ hD).2 (by nlinarith only [hh])
    linarith

private theorem bounded_loss {n : ℕ} (S : Set (J → ℝ)) (hne : S.Nonempty)
    {D : ℝ} (hD : 0 ≤ D) (A : Fin n → J → ℝ) :
    0 ≤ worstLoss S D A ∧ worstLoss S D A ≤ (n:ℝ)*D := by
  have hnn : ∀ z ∈ lossSum D A '' S, 0 ≤ z := by
    rintro _ ⟨x,_,rfl⟩
    exact Finset.sum_nonneg fun _ _ => le_min hD (le_max_right _ _)
  refine ⟨le_csInf (hne.image _) hnn,?_⟩
  obtain ⟨x,hx⟩ := hne
  apply (csInf_le (show BddBelow (lossSum D A '' S) from ⟨0,hnn⟩) ⟨x,hx,rfl⟩).trans
  exact (Finset.sum_le_sum (s := Finset.univ) (f := fun i => clip D (rowPay A x i))
    (g := fun _ => D) (fun _ _ => min_le_left _ _)).trans_eq (by simp)

/-- One-row deletion and full-board exclusion in one estimate. Here `ρ`
is the true row law, `ν` the common one-cell residual law, and `E` a
measurable good event of the reference board. `γ` is the tested tail gap. -/
theorem actual_exclusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (A B : Ω → Fin n → J → ℝ)
    (ρ : Measure (J → ℝ)) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hA : MeasurePreserving A P (Measure.pi (fun _ : Fin n => ρ))) (hB : Measurable B)
    (hΔ : MeasurePreserving (fun w i j => A w i j-B w i j) P
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : J => ν))))
    (hL : MemLp id 2 ν) (hc : ∫ x : ℝ, x ∂ν = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (h₂ : (∫ x : ℝ, x^2 ∂ν) ≤ τ^2)
    (S : Set (J → ℝ)) (hne : S.Nonempty) (hu : ∀ x ∈ S, energy x ≤ 1)
    (E : Set Ω) (hE : MeasurableSet E)
    {D b m K t γ : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (ref : ∀ ω ∈ E, ∀ x ∈ S, energy (rowPay (B ω) x) ≤ K ∧
      ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ b) ∧ m ≤ dot y (rowPay (B ω) x))
    (budget : n*(t+γ)+D + (n*τ+2*sqrt ((n:ℝ)*Fintype.card J)*τ) ≤
      P.real E*(m/b-K/D)) :
    (Measure.pi (fun _ : Fin n => ρ)).real
      {M | ∃ x ∈ S, ∃ i, ∀ j ≠ i, rowPay M x j ≤ t} ≤ exp (-(n:ℝ)*γ^2/(2*D^2)) := by
  let F := worstLoss (R := Fin n) S D
  have fm : Measurable F := BoundedDifferences.worstLoss_measurable S hD.le
  have fi (C : Ω → Fin n → J → ℝ) (hC : Measurable C) : Integrable (fun w => F (C w)) P := by
    apply (integrable_const ((n:ℝ)*D)).mono' (fm.comp hC).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      obtain ⟨hl,hh⟩ := bounded_loss S hne hD.le (C w)
      exact (abs_of_nonneg hl).le.trans hh
  have ha := fi A hA.measurable
  have hbi := fi B hB
  have hmeanB : P.real E*(m/b-K/D) ≤ ∫ w, F (B w) ∂P := by
    have H : ∀ w, E.indicator (fun _ => m/b-K/D) w ≤ F (B w) := by
      intro w
      by_cases he : w ∈ E
      · rw [indicator_of_mem he]
        apply le_csInf (hne.image _)
        rintro _ ⟨x,hx,rfl⟩
        obtain ⟨hK,y,hy,hsc⟩ := ref w he x hx
        apply (le_trans _ (score_to_loss (rowPay (B w) x) y hb hD hy))
        exact sub_le_sub (div_le_div_of_nonneg_right hsc hb.le) (div_le_div_of_nonneg_right hK hD.le)
      · rw [indicator_of_not_mem he]
        exact (bounded_loss S hne hD.le _).1
    simpa only [integral_indicator_const _ hE,smul_eq_mul] using
      integral_mono ((integrable_const _).indicator hE) hbi H
  have transfer := expected_clipped_transfer P A B ν hL hc τ hτ h₂ hΔ hA.measurable hB S hne hu hD.le
  have lower : (∫ w, F (B w) ∂P) - (∫ w, F (A w) ∂P) ≤ n*τ+2*sqrt ((n:ℝ)*Fintype.card J)*τ := by
    rw [←integral_sub hbi ha]
    apply (le_trans _ transfer)
    apply integral_mono (hbi.sub ha) (ha.sub hbi).abs
    intro w
    exact (le_abs_self _).trans_eq (abs_sub_comm ..)
  have push : (∫ w, F (A w) ∂P) = ∫ M, F M ∂Measure.pi (fun _ : Fin n => ρ) := by
    rw [←integral_map hA.measurable.aemeasurable fm.aestronglyMeasurable,hA.map_eq]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have heq : (n:ℝ)*(t+D/n+γ) = n*(t+γ)+D := by field_simp; ring
  have hmean : n*(t+D/n+γ) ≤ ∫ M, F M ∂Measure.pi (fun _ : Fin n => ρ) := by
    rw [heq,←push]
    linarith
  apply (le_trans (measureReal_mono (μ := Measure.pi (fun _ : Fin n => ρ)) ?_)
    (BoundedDifferences.worstLoss_lower_tail ρ hn S hne D (t+D/n) γ hD hγ hmean))
  rintro M ⟨x,hx,i,hr⟩
  change worstLoss S D M ≤ n*(t+D/n)
  by_contra! H
  exact nearFeasible_avoids_bad S hD.le ht M x i hr (by
    simpa only [Fintype.card_fin, mul_add, mul_div_cancel₀ _ hn'] using H) hx

/-- The actual globally selected column optimizer, normalized in Euclidean
norm, is a candidate in the one-sided feasibility event when the value is
nonpositive. This inclusion also holds at a nonunique optimum. -/
theorem selected_subset {n : ℕ} (hn : 0 < n) [Nonempty J] (S : Set (J → ℝ)) :
    {M : Fin n → J → ℝ | Selector.v M ≤ 0 ∧
        (fun j => Selector.q M j/length₂ (Selector.q M)) ∈ S} ⊆
      {M | ∃ x ∈ S, ∃ i, ∀ j ≠ i, rowPay M x j ≤ 0} := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rintro M ⟨hv,hS⟩
  refine ⟨_,hS,⟨0,hn⟩,fun i _ => ?_⟩
  have h := ((Selector.optimal M).2.2 i).trans hv
  unfold rowPay
  simp_rw [←mul_div_assoc,←Finset.sum_div]
  exact div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)

end GameUniqueness.GaussianBridge
