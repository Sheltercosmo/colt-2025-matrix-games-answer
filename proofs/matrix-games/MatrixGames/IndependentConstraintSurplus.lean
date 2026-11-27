import MatrixGames.AtomicProjectionBound
import MatrixGames.IndependentBasisTests

/-! Independent tests outside an active basis can be multiplied. Three
arbitrary subsets account for all basis rows, active columns and extra ties. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

def heavySurplus (n ℓ : ℕ) : Set (Fin (n+1) → Fin (n+1) → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    (support q).card < (tightRows A v q).card ∧
    ℓ ≤ (support q).card * ((tightRows A v q).card - (support q).card)}

/-- The minimum product of two positive integers with sum t is t−1. -/
theorem tight_count_cost {k t : ℕ} (hk : 0 < k) (ht : k < t) :
    t - 1 ≤ k*(t-k) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hg : 0 < t-k := Nat.sub_pos_of_lt ht
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hg)
  have hh : t-1 = a+b+1 := by omega
  rw [hh,hb,ha]
  nlinarith [Nat.zero_le (a*b)]

/-- Actual iid cost of a surplus face. No distributional hypothesis beyond
independence and the scalar law being a probability is needed. -/
theorem heavySurplus_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (n ℓ : ℕ) :
    iidColumns μ (n+1) (heavySurplus n ℓ) ≤ (8:ℝ≥0∞)^(n+1)*(atomMass μ)^ℓ := by
  classical
  let U := Fin (n+1)
  let ν := Measure.pi fun _ : U => μ
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let H : Set (((U → ℝ) × ℝ) × (U → ℝ)) := {z | rowDot z.2 z.1.1 = z.1.2}
  have hm : MeasurableSet H := by
    apply measurableSet_eq_fun _ (measurable_snd.comp measurable_fst)
    apply Finset.measurable_sum
    intro j _
    exact ((measurable_pi_apply j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
  let K := Finset U × Finset U × Finset U
  let E (x : K) := if Disjoint x.1 x.2.2 ∧ ℓ ≤ x.2.1.card*x.2.2.card then
    BasisTests.tests ν x.1 x.2.1 x.2.2 H ((atomMass μ)^x.2.1.card) else ∅
  have hE (x : K) : iidColumns μ (n+1) (E x) ≤ (atomMass μ)^ℓ := by
    dsimp only [E]
    split_ifs with h
    · apply (BasisTests.test_bound ν x.1 x.2.1 x.2.2 h.1 H hm _).trans
      rw [← pow_mul]
      exact pow_le_pow_right_of_le_one' (atomMass_le_one μ) h.2
    · simp
  have hcov : heavySurplus n ℓ ⊆ ⋃ x : K, E x := by
    rintro A ⟨v,p,q,hp,hq,_,hcost⟩
    obtain ⟨I,hI,hcard,hpack⟩ := BasisTests.recover hp hq
    let T := tightRows A v q \ I
    have hd : Disjoint I T := Finset.disjoint_sdiff
    have hT : T.card = (tightRows A v q).card-I.card := Finset.card_sdiff hI
    have hcost' : ℓ ≤ (support q).card*T.card := by simpa [hT,hcard] using hcost
    apply mem_iUnion.mpr ⟨(I,support q,T),?_⟩
    simp only [E,if_pos (And.intro hd hcost')]
    change ν {r | (pack (I,support q) A,r) ∈ H} ≤ (atomMass μ)^(support q).card ∧ _
    constructor
    · rw [hpack]
      exact strategy_point_le μ q v
    · intro i hi
      rw [hpack]
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  calc
    _ ≤ iidColumns μ (n+1) (⋃ x : K, E x) := measure_mono hcov
    _ ≤ ∑' _ : K, (atomMass μ)^ℓ := (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum hE)
    _ = (8:ℝ≥0∞)^(n+1)*(atomMass μ)^ℓ := by
      rw [tsum_fintype]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      congr 1
      simp only [K,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat,U]
      rw [← mul_pow,← mul_pow]
      norm_num

end GameUniqueness.AtomicBridge
