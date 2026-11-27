import MatrixGames.EquilibriumCertificates.MarkedAlternatives
import MatrixGames.EquilibriumCertificates.BernoulliMarks
import MatrixGames.EquilibriumCertificates.UnilateralDesign
import Mathlib.Topology.Algebra.Polynomial

/-! # Extracting affordable support from an adaptive stopping record -/

open Filter Set MeasureTheory ProbabilityTheory Polynomial EquilibriumCertificates
open scoped BigOperators ENNReal NNReal Topology Polynomial

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

def exposedCells (x : Answer n m) : Finset (Cell n m) :=
  Finset.univ.filter fun a => 0 < x.1 a.1 ∨ 0 < x.2 a.2

theorem exposedCells_card (x : Answer n m) :
    (exposedCells x).card = cellCount n m (support x.1).card (support x.2).card := by
  classical
  let P := support x.1
  let Q := support x.2
  have eq : exposedCells x = (P ×ˢ (Finset.univ : Finset (Fin m))) ∪ (Pᶜ ×ˢ Q) := by
    ext a
    by_cases ha : 0 < x.1 a.1
    · simp [exposedCells,P,Q,support,ha]
    · simp [exposedCells,P,Q,support,ha,le_of_not_gt ha]
  have hd : Disjoint (P ×ˢ (Finset.univ : Finset (Fin m))) (Pᶜ ×ˢ Q) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_compl.mp (Finset.mem_product.mp hb).1) (Finset.mem_product.mp ha).1
  rw [eq, Finset.card_union_of_disjoint hd]
  simp [cellCount,P,Q,Finset.card_compl,Nat.mul_comm m]

theorem exposedCells_card_strict {ε : ℝ} (x : StrictAnswer A ε) :
    (exposedCells (x.p,x.q)).card = footprint x := by
  rw [exposedCells_card, footprint]
  simp

private def signedBoard (A : Fin n → Fin m → ℝ) (S : Finset (Cell n m))
    (r : ℕ) (v : ℝ) (i : Fin n) (j : Fin m) :=
  A i j + v * (if (i,j) ∈ S then (r:ℝ)^((cellNumber n m (i,j)).val+1) else 0)

private theorem signedGain (A : Fin n → Fin m → ℝ) (S : Finset (Cell n m))
    (d : Cell n m → ℝ) (r : ℕ) (v : ℝ) :
    deviationGain d (Function.uncurry (signedBoard A S r v)) =
      deviationGain d (Function.uncurry A) + v * ∑ a ∈ S, d a * (r:ℝ)^((cellNumber n m a).val+1) := by
  simp only [deviationGain, Function.uncurry, signedBoard, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  simp only [Prod.mk.eta, Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl; intro a _; ring

private theorem eventually_large (S : Finset (Cell n m)) (d : Cell n m → ℝ)
    {a : Cell n m} (ha : a ∈ S) (hd : d a ≠ 0) (L : ℝ) :
    ∀ᶠ r : ℕ in atTop, L < |∑ b ∈ S, d b * (r:ℝ)^((cellNumber n m b).val+1)| := by
  let e (b : Cell n m) := (cellNumber n m b).val + 1
  have inj : Function.Injective e := by
    intro b k h
    exact (cellNumber n m).injective (Fin.ext (Nat.add_right_cancel h))
  let f : ℝ[X] := ∑ b ∈ S, monomial (e b) (d b)
  have hf : f.coeff (e a) ≠ 0 := by
    simpa [f, finset_sum_coeff, coeff_monomial, inj.eq_iff, ha] using hd
  have hdeg : 0 < degree f := lt_of_lt_of_le (by exact_mod_cast Nat.zero_lt_succ _)
    (le_degree_of_ne_zero hf)
  have ht : Tendsto (fun r : ℕ => ‖(r:ℝ)‖) atTop atTop := by
    simpa [Real.norm_eq_abs] using (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := (f.tendsto_norm_atTop hdeg ht).eventually (eventually_gt_atTop L)
  simpa [f, e, Real.norm_eq_abs, eval_finset_sum, eval_monomial] using hh

private def eitherDeviation (x : Answer n m) : Fin n ⊕ Fin m → Cell n m → ℝ :=
  Sum.elim (rowDeviation x.1 x.2) (colDeviation x.1 x.2)

private theorem contrast_at_exposed [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    (x : Answer n m) {a : Cell n m} (ha : a ∈ exposedCells x) :
    ∃ k, eitherDeviation x k a ≠ 0 := by
  rcases (Finset.mem_filter.mp ha).2 with hp|hq
  · by_cases he : x.2 a.2 = 1
    · obtain ⟨j, hj⟩ := exists_ne a.2
      refine ⟨.inr j, ?_⟩
      simp [eitherDeviation, colDeviation, unitWeight, Ne.symm hj, he, hp.ne']
    · refine ⟨.inr a.2, mul_ne_zero hp.ne' ?_⟩
      simpa [unitWeight] using sub_ne_zero.mpr he
  · by_cases he : x.1 a.1 = 1
    · obtain ⟨i, hi⟩ := exists_ne a.1
      refine ⟨.inl i, ?_⟩
      simp [eitherDeviation, rowDeviation, unitWeight, Ne.symm hi, he, hq.ne']
    · refine ⟨.inl a.1, mul_ne_zero ?_ hq.ne'⟩
      simpa [unitWeight] using sub_ne_zero.mpr (Ne.symm he)

private theorem fails_of_contrast (B : Fin n → Fin m → ℝ) (x : Answer n m)
    {ε : ℝ} (k : Fin n ⊕ Fin m) (h : ε < deviationGain (eitherDeviation x k) (Function.uncurry B)) :
    ¬Good B ε x.1 x.2 := by
  intro hg
  cases k with
  | inl i =>
    change ε < deviationGain (rowDeviation x.1 x.2 i) _ at h
    rw [rowDeviation_gain] at h
    exact (not_lt_of_ge (hg.2.2.1 i)) h
  | inr j =>
    change ε < deviationGain (colDeviation x.1 x.2 j) _ at h
    rw [colDeviation_gain] at h
    exact (not_lt_of_ge (hg.2.2.2 j)) h

/-- A single global random sign suffices for all marked entries. The threshold
in dimension of the perturbation parameter may depend on the returned pair. -/
theorem eventually_one_sign_fails [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    (A : Fin n → Fin m → ℝ) (S : Finset (Cell n m)) (x : Answer n m)
    (hh : ¬Disjoint S (exposedCells x)) (ε : ℝ) :
    ∀ᶠ b : ℕ in atTop, ¬ Good (signedBoard A S b 1) ε x.1 x.2 ∨
                          ¬ Good (signedBoard A S b (-1)) ε x.1 x.2 := by
  obtain ⟨a, ha, hax⟩ := Finset.not_disjoint_iff.mp hh
  obtain ⟨k, hk⟩ := contrast_at_exposed x hax
  let d := eitherDeviation x k
  let g := deviationGain d (Function.uncurry A)
  filter_upwards [eventually_large S d ha hk (ε - g)] with r h
  rcases lt_abs.mp h with hplus|hminus
  · left; apply fails_of_contrast _ x k
    rw [signedGain, one_mul]; dsimp [g,d] at hplus; linarith
  · right; apply fails_of_contrast _ x k
    rw [signedGain, neg_one_mul]; dsimp [g,d] at hminus; linarith

def stoppedWith (P : Rule n m) (U : Answer n m → Prop) : Set (Tape n m) :=
  {ω | ∃ t, firstStop P t ω ∧ U (P.advice t (atStage P ω t))}

theorem measurable_stoppedWith (P : Rule n m) {U : Answer n m → Prop}
    (hU : MeasurableSet {x | U x}) : MeasurableSet (stoppedWith P U) := by
  unfold stoppedWith firstStop
  simp only [setOf_exists, setOf_and, setOf_forall]
  apply MeasurableSet.iUnion; intro t
  exact ((stops_measurable P _).inter (MeasurableSet.iInter fun j => (stops_measurable P _).compl)).inter
    (((P.advice_m t).comp (measurable_atStage P t)) hU)

theorem measure_eventually_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) (F : ℕ → Set Ω) (C : ℝ≥0∞)
    (hG : ∀ ω ∈ G, ∀ᶠ r : ℕ in atTop, ω ∈ F r) (hF : ∀ r, μ (F r) ≤ C) : μ G ≤ C := by
  let U := fun t : ℕ => ⋂ r ≥ t, F r
  have hm : Monotone U := fun i j hij _ hω => by
    simp only [U, mem_iInter] at hω ⊢; exact fun r hr => hω r (hij.trans hr)
  have hsub : G ⊆ ⋃ i, U i := by
    intro ω hω
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hG ω hω)
    exact mem_iUnion.mpr ⟨N, by simpa only [U, mem_iInter] using hN⟩
  apply (measure_mono hsub).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun i => (measure_mono (show U i ⊆ F i from fun _ hw =>
    mem_iInter.mp (mem_iInter.mp hw i) le_rfl)).trans (hF i)

theorem marked_footprint_probability [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {P : Rule n m} {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (E : CellLaws A c) (S : Finset (Cell n m)) :
    law E (stoppedWith P fun x => ¬ Disjoint S (exposedCells x)) ≤
      2 * (ENNReal.ofReal δ + ∑ a ∈ S, law E (hits P (cellNumber n m) (cellNumber n m a))) := by
  let err (r : ℕ) (v : ℝ) := error P (signedBoard A S r v) ε
  apply measure_eventually_bounded _ _ (fun r => err r 1 ∪ err r (-1))
  · rintro ω ⟨t, ht, hh⟩
    filter_upwards [eventually_one_sign_fails A S _ hh ε] with r hr
    rcases hr with h|h
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  · intro r
    have h v := marked_alternative_bound hc E (signedBoard A S r v) S (by
      intro a ha; simp [signedBoard,ha])
    exact (measure_union_le _ _).trans (by rw [two_mul]; exact add_le_add (h 1) (h (-1)))

private theorem measurable_exposes (a : Cell n m) :
    MeasurableSet {x : Answer n m | a ∈ exposedCells x} := by
  simp only [exposedCells, Finset.mem_filter, Finset.mem_univ, true_and, setOf_or]
  exact (measurableSet_lt measurable_const (measurable_fst.eval (a:=a.1))).union
    (measurableSet_lt measurable_const (measurable_snd.eval (a:=a.2)))

private theorem measurable_overlap (S : Finset (Cell n m)) :
    MeasurableSet {x : Answer n m | ¬Disjoint S (exposedCells x)} := by
  simp only [Finset.not_disjoint_iff, setOf_exists, setOf_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter (measurable_exposes a)

theorem measurable_large (k : ℕ) :
    MeasurableSet {x : Answer n m | k ≤ (exposedCells x).card} := by
  have eq : {x : Answer n m | k ≤ (exposedCells x).card} =
      {x | ∃ U : Finset (Cell n m), k ≤ U.card ∧ ∀ a ∈ U, a ∈ exposedCells x} := by
    ext x; constructor
    · intro h; exact ⟨exposedCells x,h,fun _ h => h⟩
    · rintro ⟨U,hk,hU⟩; exact hk.trans (Finset.card_le_card hU)
  rw [eq]
  simp only [setOf_exists, setOf_and, setOf_forall]
  exact MeasurableSet.iUnion fun U => (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => measurable_exposes a)

/-- Operational extraction bound at an arbitrary footprint threshold k. -/
theorem large_footprint_probability [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {P : Rule n m} {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (E : CellLaws A c) (k : ℕ) (ρ : ℝ≥0∞) (hρ : ρ ≤ 1) :
    (1-(1-ρ)^k) * law E (stoppedWith P fun x => k ≤ (exposedCells x).card) ≤
      2 * (ENNReal.ofReal δ + ρ * expected P E) := by
  classical
  let π := BernoulliMarks.weight (I:=Cell n m) ρ
  let μ := law E
  let G := stoppedWith P fun x => k ≤ (exposedCells x).card
  let H (S : Finset (Cell n m)) := stoppedWith P fun x => ¬Disjoint S (exposedCells x)
  let visit (a : Cell n m) := μ (hits P (cellNumber n m) (cellNumber n m a))
  let C := (1-(1-ρ)^k)
  have mH S : MeasurableSet (H S) := measurable_stoppedWith _ (measurable_overlap S)
  have mG : MeasurableSet G := measurable_stoppedWith _ (measurable_large k)
  have ind ω : C * G.indicator (fun _ => (1:ℝ≥0∞)) ω ≤
      ∑ S, π S * (H S).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    by_cases hg : ω ∈ G
    · rw [indicator_of_mem hg, mul_one]
      obtain ⟨t,ht,hk⟩ := hg
      let x := P.advice t (atStage P ω t)
      have lecard : k ≤ (exposedCells x).card := hk
      calc
        _ ≤ 1-(1-ρ)^(exposedCells x).card := tsub_le_tsub_left
          (pow_le_pow_of_le_one (zero_le _) tsub_le_self lecard) _
        _ = _ := (BernoulliMarks.hit ρ hρ (exposedCells x)).symm
        _ ≤ _ := by
          apply Finset.sum_le_sum; intro S _
          by_cases h : Disjoint S (exposedCells x)
          · simp [h]
          · have hx : ω ∈ H S := ⟨t,ht,h⟩
            simp [h,indicator_of_mem hx,π]
    · simp [indicator_of_not_mem hg]
  have ih (U : Set (Tape n m)) (hU : MeasurableSet U) (v : ℝ≥0∞) :
      (∫⁻ ω, v * U.indicator (fun _ => (1:ℝ≥0∞)) ω ∂μ) = v * μ U := by
    rw [lintegral_const_mul _ (measurable_const.indicator hU), lintegral_indicator hU]; simp
  have hleft : C * μ G ≤ ∑ S, π S * μ (H S) := by
    rw [← ih G mG C]
    refine (lintegral_mono ind).trans_eq ?_
    rw [lintegral_finset_sum _ fun S _ => measurable_const.mul (measurable_const.indicator (mH S))]
    exact Finset.sum_congr rfl fun S _ => ih _ (mH S) _
  have total : ∑ a, visit a ≤ expected P E := by
    have he : ∑ a, visit a = ∑ i, μ (hits P (cellNumber n m) i) :=
      Fintype.sum_equiv (cellNumber n m) _ _ fun _ => rfl
    rw [he]; exact sum_hit_probabilities_le_expected P _ E
  have he S : π S * (∑ a ∈ S, visit a) =
      ∑ a, (if a ∈ S then π S else 0) * visit a := by
    rw [Finset.mul_sum]; simp [ite_mul, ← Finset.sum_filter]
  calc
    _ ≤ _ := hleft
    _ ≤ ∑ S, π S * (2*(ENNReal.ofReal δ + ∑ a ∈ S, visit a)) :=
      Finset.sum_le_sum fun S _ => mul_le_mul_left' (marked_footprint_probability hc E S) _
    _ = 2*(ENNReal.ofReal δ + ρ * ∑ a, visit a) := by
      simp_rw [mul_left_comm (π _) 2 _, ← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, he]
      rw [← Finset.sum_mul, BernoulliMarks.normalized ρ hρ, one_mul, Finset.sum_comm]
      have hinc (a : Cell n m) : (∑ S, if a ∈ S then π S else 0) = ρ :=
        BernoulliMarks.inclusion ρ hρ a
      simp_rw [← Finset.sum_mul, hinc, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_left' (add_le_add_left (mul_le_mul_left' total _) _) _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
