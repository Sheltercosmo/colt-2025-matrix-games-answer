import MatrixGames.SmallSupportRowScreening
import MatrixGames.BinomialSingularityTransform
import MatrixGames.SupportDeletionLikelihood

/-! Exponentially few boards have a row with too many large entries, for
a fixed tail threshold depending on the desired exceptional fraction. -/
namespace GameUniqueness.RowOutliers
open ActualDeletion ActualSupport MeasureTheory ProbabilityTheory Finset Set Real Filter
open scoped Topology ENNReal BigOperators

theorem rare (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) (hδ : 0<δ) :
    ∃ B≥(1:ℝ), ∃ C>0, ∃ c>0, ∀ᶠ N : ℕ in atTop,
      (law μ N N).real {z | ∃ i : Fin N,
        ⌊δ*N⌋₊ < (Finset.univ.filter (fun j => B<z (i,j))).card} ≤ C*exp (-c*N) := by
  classical
  let a := (log 2+2)/δ
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨B,B1,hB⟩ := (eventually_ge_atTop (1:ℝ)).and
    ((tendsto_cdf_atTop μ).eventually_const_lt (show 1-exp (-a)<1 by linarith [exp_pos (-a)])) |>.exists
  have small : μ.real (Set.Ioi B)≤exp (-a) := by
    rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,←cdf_eq_real]
    linarith only [hB]
  refine ⟨B,B1,1,zero_lt_one,1,zero_lt_one, .of_forall fun N => ?_⟩
  let ν := Measure.pi fun _ : Fin N => μ
  let X (S : Finset (Fin N)) : Set (Fin N → ℝ) :=
    Set.univ.pi fun j => if j∈S then Set.Ioi B else Set.univ
  have size (S : Finset (Fin N)) : ν.real (X S) = (μ.real (Ioi B))^S.card := by
    simp only [Measure.real,ν,X,Measure.pi_pi,ENNReal.toReal_prod]
    simp [apply_ite,Finset.prod_ite_mem]
  let E := {r : Fin N → ℝ | ⌊δ*N⌋₊ < (univ.filter (fun j => B<r j)).card}
  let U := univ.filter (fun S : Finset (Fin N) => ⌊δ*N⌋₊<S.card)
  have inc : E ⊆ ⋃ S∈U, X S := by
    intro r hr
    let S := univ.filter fun j => B<r j
    refine mem_iUnion₂.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hr⟩,fun j _ => ?_⟩
    by_cases hj : j∈S
    · simpa [hj] using (mem_filter.mp hj).2
    · simp [hj]
  have each (S) (hs : S∈U) : ν.real (X S) ≤ exp (-a*δ*N) := by
    have large : δ*N≤S.card := (Nat.lt_of_floor_lt (mem_filter.mp hs).2).le
    rw [size]
    apply (pow_le_pow_left₀ measureReal_nonneg small S.card).trans
    rw [←Real.exp_nat_mul]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left large ha.le]
  have row := ((measureReal_mono (μ:=ν) inc).trans (measureReal_biUnion_finset_le _ _)).trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul] at row
  have uc : U.card≤2^N := by
    simpa only [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] using (Finset.card_le_card (filter_subset _ _) : U.card≤Finset.univ.card)
  have rb : ν.real E ≤ exp (-(2:ℝ)*N) := by
    apply row.trans
    have ucr : (U.card:ℝ)≤(2:ℝ)^N := by exact_mod_cast uc
    apply (mul_le_mul_of_nonneg_right ucr (exp_pos _).le).trans_eq
    rw [show (2:ℝ)^N=exp (N*log 2) by rw [exp_nat_mul,exp_log (by norm_num)],← exp_add]
    congr 1
    dsimp [a]
    field_simp
    ring
  let rowMap := fun (i : Fin N) (z : Flat N N) (j : Fin N) => z (i,j)
  have b (i : Fin N) : (law μ N N).real (rowMap i ⁻¹' E)≤exp (-(2:ℝ)*N) := by
    let emb : Fin N ↪ Fin N × Fin N := ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
    exact (ENNReal.toReal_mono (measure_ne_top ν E) ((TieRates.iid_restrict μ emb).measure_preimage_le E)).trans rb
  have sub : {z | ∃ i : Fin N, ⌊δ*N⌋₊ < (univ.filter (fun j => B<z (i,j))).card} ⊆ ⋃ i∈(univ:Finset (Fin N)), rowMap i ⁻¹' E :=
    fun _ ⟨i,h⟩ => mem_iUnion₂.mpr ⟨i,mem_univ _,h⟩
  have t := ((measureReal_mono (μ:=law μ N N) sub).trans (measureReal_biUnion_finset_le _ _)).trans (sum_le_sum fun i _ => b i)
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  exact t.trans (by simpa using linear_mul_exp_le (N:ℝ) 2 (by norm_num))

end GameUniqueness.RowOutliers
