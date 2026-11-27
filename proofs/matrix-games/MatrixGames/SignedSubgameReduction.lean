import MatrixGames.NegativeSubgameScreening
import MatrixGames.MixedSingularityAndTieDecay
import MatrixGames.MixedLawExponentialUniqueness

namespace GameUniqueness.MixedUniqueness
open MeasureTheory Set AtomicBridge
open scoped ENNReal

private def Rare (μ : Measure ℝ) (E : (n : ℕ) → Set (Fin (n+1) → Fin (n+1) → ℝ)) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ, (iidColumns μ (n+1)).real (E n) ≤ C*Real.exp (-c*(n+1))

private theorem rare_union {μ : Measure ℝ} [IsProbabilityMeasure μ] {E F}
    (he : Rare μ E) (hf : Rare μ F) : Rare μ (fun n => E n ∪ F n) := by
  obtain ⟨c,hc,C,hC,b₁⟩ := he
  obtain ⟨d,hd,D,hD,b₂⟩ := hf
  refine ⟨min c d,lt_min hc hd,C+D,add_pos hC hD,fun n => ?_⟩
  haveI : IsProbabilityMeasure (iidColumns μ (n+1)) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  have u := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c d)) hn)
  have v := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c d)) hn)
  rw [add_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    ((b₁ n).trans (mul_le_mul_of_nonneg_left u hC.le))
    ((b₂ n).trans (mul_le_mul_of_nonneg_left v hD.le)))

/-- The negative and zero value branches use a conditional rectangular
sign bound and the exact rank identity for zero value, respectively. -/
theorem long_of_positive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ)
    (ha : (atomMass μ).toReal/2 < a) (hd : (atomMass μ).toReal < 1)
    (pos : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ, (iidColumns μ (n+1)).real
        {A | ∃ v p q, 0<v ∧ RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
          (support q).card < (tightRows A v q).card ∧ a*(n+1:ℕ) ≤ ((tightRows A v q).card:ℝ)}
        ≤ C*Real.exp (-c*(n+1))) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0<N →
      (iidColumns μ N).real (longSurplus N a) ≤ C*Real.exp (-c*N) := by
  obtain ⟨M,h,hh,h1,c,hc,C,hC,missing⟩ := missingScreen_exponential μ sym a ha hd
  obtain ⟨d,hd',D,hD,neg⟩ := negativeScreens_exponential μ sym h hh.le h1 M
  obtain ⟨e,he,E,hE,zero⟩ := mixed_tie_exponential μ sym hd
  let Z := fun n : ℕ => {A : Fin (n+1) → Fin (n+1) → ℝ |
    boardValue (Nat.succ_pos n) (fun i j => A j i) = 0}
  have rz : Rare μ Z := by
    refine ⟨e,he,E,hE,fun n => ?_⟩
    haveI : IsProbabilityMeasure (iidColumns μ (n+1)) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
    have ht := (iidColumns_transpose μ (n+1)).measure_preimage_le
      {A | boardValue (Nat.succ_pos n) A = 0}
    exact (ENNReal.toReal_mono (measure_ne_top _ _) ht).trans (by simpa using zero _ (Nat.succ_pos n))
  have rn : Rare μ (fun n => negativeScreens (n+1) M h) :=
    ⟨d,hd',D,hD,fun n => by simpa using neg (n+1)⟩
  have rm : Rare μ (fun n => missingScreen (n+1) M a h) := ⟨c,hc,C,hC,missing⟩
  obtain ⟨f,hf,F,hF,cover⟩ := rare_union pos (rare_union rz (rare_union rm rn))
  refine ⟨f,hf,F,hF,fun N hn => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  haveI : IsProbabilityMeasure (iidColumns μ (n+1)) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  rw [Nat.cast_succ]
  refine le_trans ?_ (cover n)
  apply measureReal_mono (μ := iidColumns μ (n+1)) (h₂ := measure_ne_top _ _)
  rintro A ⟨v,p,q,hp,hq,hs,ht⟩
  rcases lt_trichotomy 0 v with hv | hv | hv
  · exact Or.inl ⟨v,p,q,hv,hp,hq,hs,ht⟩
  · right; left
    obtain ⟨p',q',hp',hq'⟩ := boardValue_spec (Nat.succ_pos n) (fun i j => A j i)
    exact (saddle_value_unique hp' hq' hp hq.1).trans hv.symm
  · right; right
    by_cases s : hasScreen M h A v q
    · obtain ⟨I,K,_,_,i,k,_,sub,sz⟩ := s
      exact Or.inr ⟨I,K,i,k,sz,q,hq.1.1,sub,fun j => (hq.1.2 j).trans_lt hv⟩
    · exact Or.inl ⟨v,p,q,hp,hq,hs,ht,s⟩

end GameUniqueness.MixedUniqueness
