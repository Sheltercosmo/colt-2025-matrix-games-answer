import MatrixGames.WinningStrategyShape
import MatrixGames.HammingBallEntropy

/-! An adaptive choice of a small positive fraction of exceptional rows is allowed.
Sign symmetry converts each set of violated inequalities into a feasible board
of exactly the original iid distribution. -/
namespace GameUniqueness.RowDeletionExclusion
open MeasureTheory ProbabilityTheory Filter Set ActualSupport ActualDeletion FeasibleShape
  Residual GaussianBridge Real
open scoped Topology BigOperators

def badAfter (n : ℕ) (η b : ℝ) (r : ℕ) : Set (Flat (n+1) (n+1)) :=
  {z | ∃ (x : Fin (n+1) → ℝ), (∀ i,0≤x i) ∧ energy x=1 ∧ separated n η x ∧
    ∃ T : Finset (Fin (n+1)), T.card≤r ∧ ∀ i∉T, rowPay (readBoard z) x i≤b}

private def flip {N : ℕ} (H : Finset (Fin N)) (z : Flat N N) (ij : Fin N × Fin N) :=
  if ij.1∈H then -z ij else z ij

private theorem flip_pres (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (H : Finset (Fin N)) :
    MeasurePreserving (flip H) (law μ N N) (law μ N N) := by
  apply BandLaw.preserve_coordinates μ (fun (ij : Fin N × Fin N) (x : ℝ) => if ij.1∈H then -x else x)
  intro ij
  by_cases h : ij.1∈H
  · simpa [h] using sym
  · simpa [h] using (MeasurePreserving.id μ)

theorem finite_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n r : ℕ) (η b : ℝ) (hb : 0≤b) :
    (law μ (n+1) (n+1)).real (badAfter n η b r) ≤
      ((maskBall (∅ : Finset (Fin (n+1))) r).card:ℝ)*(law μ (n+1) (n+1)).real (bad n η b) := by
  classical
  let N := n+1
  let P := law μ N N
  let M := maskBall (∅ : Finset (Fin N)) r
  let S := bad n η b
  have sub : badAfter n η b r ⊆ ⋃ H∈M, (flip H) ⁻¹' S := by
    rintro z ⟨x,nneg,unit,sep,T,hr,rows⟩
    let H := T.filter (fun i => b < rowPay (readBoard z) x i)
    have hcard : H.card≤r := (Finset.card_le_card (Finset.filter_subset ..)).trans hr
    have hM : H∈M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [symmDiff] using hcard⟩
    refine mem_iUnion₂.mpr ⟨H,hM,x,nneg,unit,sep,fun i => ?_⟩
    by_cases hi : i∈H
    · have large := (Finset.mem_filter.mp hi).2
      simpa [rowPay,readBoard,flip,hi,Finset.sum_neg_distrib] using
        (show -(rowPay (readBoard z) x i)≤b by linarith)
    · have small : rowPay (readBoard z) x i≤b := by
        by_cases ht : i∈T
        · exact le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨ht,h⟩))
        · exact rows i ht
      simpa [rowPay,readBoard,flip,hi] using small
  have each (H : Finset (Fin N)) : P.real ((flip H) ⁻¹' S) ≤ P.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((flip_pres μ sym H).measure_preimage_le S)
  have total := (measureReal_mono (μ:=P) sub).trans ((measureReal_biUnion_finset_le M _).trans
    (Finset.sum_le_sum (fun H _ => each H)))
  simpa only [Finset.sum_const,nsmul_eq_mul] using total

theorem of_exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (geom : exclusion μ) (η : ℝ) (hη : 0<η) :
    ∃ b>0, ∃ δ : ℝ, 0<δ ∧ ∃ c>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,
      (law μ (n+1) (n+1)).real (badAfter n η b ⌊δ*(n+1:ℕ)⌋₊) ≤ C*exp (-c*(n+1)) := by
  obtain ⟨b,hb,c,hc,C,hC,rare⟩ := geom η hη
  obtain ⟨δ,hδ,count⟩ := small_entropy (c/2) (half_pos hc)
  refine ⟨b,hb,δ,hδ,c/2,half_pos hc,C,hC,?_⟩
  filter_upwards [rare] with n r
  let N := n+1
  let R := ⌊δ*(N:ℝ)⌋₊
  have m := count N R ∅ (Nat.floor_le (mul_nonneg hδ.le (Nat.cast_nonneg _)))
  have e := (finite_bound μ sym n R η b hb.le).trans (mul_le_mul m r measureReal_nonneg (exp_pos _).le)
  apply e.trans_eq
  rw [mul_left_comm,←exp_add]
  congr 2
  dsimp only [N]
  push_cast
  ring

end GameUniqueness.RowDeletionExclusion
