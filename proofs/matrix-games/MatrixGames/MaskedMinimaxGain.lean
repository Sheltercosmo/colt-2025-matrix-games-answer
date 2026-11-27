import MatrixGames.GaussianMinimaxExclusion
import MatrixGames.HammingBallEntropy
namespace GameUniqueness.MaskedGain
open MeasureTheory ProbabilityTheory ActualDeletion ActualSupport Real Residual GaussianExclusion Filter Set
open scoped BigOperators Topology NNReal

def shell (n : ℕ) (η : ℝ) (H : Finset (Fin (n+1))) : Set (Fin (n+1) → ℝ) :=
  {x | x∈directions n η ∧ ∀ j∉H, |x j| ≤ ((n+1:ℕ):ℝ)^(-2/5:ℝ)}

private theorem select_mask {N : ℕ} (hn : 0<N) (x : Fin N → ℝ) (unit : energy x=1) :
    ∃ H : Finset (Fin N), (H.card:ℝ)≤(N:ℝ)^(4/5:ℝ) ∧ ∀ j∉H, |x j|≤(N:ℝ)^(-2/5:ℝ) := by
  classical
  let p := (N:ℝ)^(-2/5:ℝ)
  let H := Finset.univ.filter (fun j => p < |x j|)
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have pp : 0<p := Real.rpow_pos_of_pos hn' _
  have sz : (H.card:ℝ)*p^2 ≤ 1 := by
    calc
      _ = ∑ _ ∈ H, p^2 := by simp
      _ ≤ ∑ j∈H, (x j)^2 := Finset.sum_le_sum fun j hj => by
        simpa only [sq_abs] using pow_le_pow_left₀ pp.le (Finset.mem_filter.mp hj).2.le 2
      _ ≤ energy x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = 1 := unit
  have factor : ((N:ℝ)^(4/5:ℝ))*p^2=1 := by
    dsimp [p]
    rw [←Real.rpow_mul_natCast hn'.le,←Real.rpow_add hn']
    norm_num
  exact ⟨H,(le_of_mul_le_mul_right (sz.trans_eq factor.symm) (sq_pos_of_pos pp)),
    fun j hj => le_of_not_gt (fun ht => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))⟩

def gain (μ : Measure ℝ) : Prop := ∀ η>0, ∃ m>0, ∃ L>0, ∀ ρ>0,
  ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Fin (n+1)), (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) →
    (shell n η H).Nonempty → ∃ G : RawGrid (n+1) (shell n η H) ρ L,
      m*sqrt (n+1:ℕ) ≤ ∫ z, G.score z ∂law μ (n+1) (n+1)

/-- Passing from each prescribed heavy-column mask to all near-feasible directions. -/
theorem exclusion_of_mask_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (input : ∀ η>0, ∃ b>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Fin (n+1)),
      (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) →
      (law μ (n+1) (n+1)).real {z | ∃ x∈shell n η H, ∀ i, rowPay (readBoard z) x i≤b} ≤
        exp (-c*(n+1:ℕ))) : FeasibleShape.exclusion μ := by
  classical
  intro η hη
  obtain ⟨b,hb,c,hc,grids⟩ := input η hη
  obtain ⟨δ,hδ,entropy⟩ := small_entropy (c/2) (half_pos hc)
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have small := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/5:ℝ))).comp grow).eventually_lt_const hδ
  refine ⟨b,hb,c/2,half_pos hc,1,zero_lt_one,?_⟩
  filter_upwards [grids,small] with n hg hs
  let N := n+1
  let r := ⌊(N:ℝ)^(4/5:ℝ)⌋₊
  let M := maskBall (∅ : Finset (Fin N)) r
  let P := law μ N N
  let E (H : Finset (Fin N)) : Set (Flat N N) := {z | ∃ x∈shell n η H, ∀ i, rowPay (readBoard z) x i≤b}
  have pos : 0<(N:ℝ) := by exact_mod_cast Nat.succ_pos n
  have nr : (r:ℝ)≤(N:ℝ)^(4/5:ℝ) := Nat.floor_le (Real.rpow_nonneg pos.le _)
  have rn : (r:ℝ)≤δ*N := by
    apply nr.trans
    have eqn : (N:ℝ)^(4/5:ℝ)=(N:ℝ)^(-(1/5:ℝ))*(N:ℝ) := by
      rw [←Real.rpow_add_one pos.ne']; norm_num
    rw [eqn]; exact mul_le_mul_of_nonneg_right hs.le pos.le
  have weight := entropy N r ∅ rn
  have sub : FeasibleShape.bad n η b ⊆ ⋃ H∈M, E H := by
    rintro z ⟨x,hx,u,s,won⟩
    obtain ⟨H,h,light⟩ := select_mask (Nat.succ_pos n) x u
    exact mem_iUnion₂.mpr ⟨H,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa [symmDiff] using (Nat.le_floor h : H.card≤r)⟩,x,⟨⟨hx,u,s⟩,light⟩,won⟩
  have each H (hh : H∈M) : P.real (E H) ≤ exp (-c*N) := by
    have h : H.card≤r := by simpa [symmDiff] using (Finset.mem_filter.mp hh).2
    exact hg H ((show (H.card:ℝ)≤r by exact_mod_cast h).trans nr)
  have U := (measureReal_mono (μ:=P) sub).trans ((measureReal_biUnion_finset_le M E).trans (Finset.sum_le_sum each))
  apply U.trans
  simp only [Finset.sum_const,nsmul_eq_mul,one_mul]
  apply (mul_le_mul_of_nonneg_right weight (exp_pos _).le).trans_eq
  rw [←Real.exp_add]
  congr 1
  dsimp [N]; push_cast; ring

/-- Exponential row concentration is applied separately to each mask.
The entropy of all masks of cardinality at most N^(4/5) is o(N). -/
theorem exclusion_of_gain (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : 0<v)
    (sg : HasSubgaussianMGF id v μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (base : gain μ) : FeasibleShape.exclusion μ := by
  apply exclusion_of_mask_probability μ
  intro η hη
  obtain ⟨m,hm,L,hL,grids⟩ := base η hη
  obtain ⟨b,hb,c,hc,ρ,hρ,bound⟩ := subset_gain_bound μ hv sg h₂ m L hm hL
  refine ⟨b,hb,c,hc,?_⟩
  filter_upwards [grids ρ hρ] with n g
  intro H card
  exact bound (n+1) (Nat.succ_pos _) (shell n η H) (fun _ hx => hx.1.2.1) (g H card)
end GameUniqueness.MaskedGain
