import MatrixGames.ObservableNonuniquenessBound
import MatrixGames.RowDeletedCandidatePools

namespace GameUniqueness.ProfileUniqueness
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport
  VertexLatticeBounds DeletedCandidatePool
open scoped Topology BigOperators ENNReal

/-- At prescribed geometric tolerances there is a common good event, a
fixed allowable excess of tight equations and a deleted-row radius. -/
def readyProbability (μ : Measure ℝ) : Prop :=
  ∀ (e η δ : ℝ), 0<e → 0<η → 0<δ →
    ∃ (D : ℕ) (b B : ℝ) (r : ℕ → ℕ), 0≤b ∧ ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop,
      let N := n+1
      1≤r n ∧ (r n:ℝ)≤δ*N ∧ (D:ℝ)≤δ*N ∧
      (law μ N N).real {z | ¬(ready (r n) D b e η B z ∧ ∀ v p q,
        RowOptimalAt (readBoard z) v p → IsVertex (ColOptimalAt (readBoard z) v) q →
          (1/4:ℝ)*N≤((support q).card:ℝ))} ≤ C*exp (-c*N)

theorem of_ready (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (prof : profile μ)
    (obs : readyProbability μ) :
    ∃ c>0, ∃ C>0, ∀ N : ℕ, 0<N →
      (law μ N N).real (badSupportBoards N)≤C*exp (-c*N) := by
  obtain ⟨e,he,A,hA,a,ha,points⟩ := vertices μ sym h₂ hv geom prof (1/4) (by norm_num)
  obtain ⟨ε,hε,η,hη,δ,hδ,lists⟩ := exists_pool (e/2) (half_pos he)
  obtain ⟨D,b,B,r,hb,C,hC,c,hc,R⟩ := obs ε η δ hε hη hδ
  let f := min a (min c (e/4))
  have hf : 0<f := lt_min ha (lt_min hc (by positivity))
  let K := 2*(C+A+4/e)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨f,hf,ObservableTieBound.positive_sizes μ hK hf ?_⟩
  filter_upwards [R,points] with n readyN pointN
  let N := n+1
  obtain ⟨one,small,smallD,pr⟩ := readyN
  obtain ⟨pool,meas,cap,localize⟩ := lists n (r n) D b B hb one small smallD
  let W : Set (Flat N N) := {z | ready (r n) D b ε η B z ∧ ∀ v p q,
    RowOptimalAt (readBoard z) v p → IsVertex (ColOptimalAt (readBoard z) v) q →
      (1/4:ℝ)*N≤((support q).card:ℝ)}
  have fin := ObservableTieBound.finite μ sym n e he W (fun _ hw => hw.2) pool meas cap
    (fun A h => localize A h.1)
  have decay (t : ℝ) (ht : f≤t) : exp (-t*N)≤exp (-f*N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg N))
  have p := pointN.trans (mul_le_mul_of_nonneg_left (decay a (min_le_left ..)) hA.le)
  have q := pr.trans (mul_le_mul_of_nonneg_left (decay c ((min_le_right ..).trans (min_le_left ..))) hC.le)
  have s := mul_le_mul_of_nonneg_left (decay (e/4) ((min_le_right ..).trans (min_le_right ..))) (show 0≤4/e by positivity)
  apply fin.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add q p) s) zero_le_two).trans_eq (by dsimp only [K]; ring)

end GameUniqueness.ProfileUniqueness
