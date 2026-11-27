import MatrixGames.EquilibriumCertificates.HiddenMarkSearch
import MatrixGames.EquilibriumCertificates.GaussianRiskTransfer

/-! # The cost of discovering a hidden row

A family differs from its reference at the unknown marked cell in one row.
When distinct hidden rows have disjoint sets of admissible answers, a fixed
budget permits at most one successful guess without querying that marked cell.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m r k : ℕ}

def solved (P : Rule n m) (A : Board n m) (ε : ℝ) (u : ℕ) :=
  returnedBy P u (fun x => Good A ε x.1 x.2)

theorem measurable_solved (P : Rule n m) (A : Board n m) (ε : ℝ) (u : ℕ) :
    MeasurableSet (solved P A ε u) :=
  measurable_returnedBy P u (measurable_pair_valid measurable_const measurable_fst measurable_snd ε)

private theorem solved_reference (P : Rule n m) (A B : Board n m) (a : Cell n m)
    (agree : ∀ b : Cell n m, b≠a → A b.1 b.2 = B b.1 b.2) (z : ℝ) (u : ℕ)
    (avoids : a∉seen P A z u) {ε : ℝ} (good : exactTape B z ∈ solved P B ε u) :
    exactTape A z ∈ returnedBy P u (fun x => Good B ε x.1 x.2) := by
  have eq t (ht : t≤u) : atStage P (exactTape A z) t = atStage P (exactTape B z) t := by
    apply histories_agree
    intro s hs pe
    rw [←pe]
    exact agree _ (fun h => avoids ((mem_seen ..).mpr ⟨⟨s,hs.trans_le ht⟩,h⟩))
  obtain ⟨t,first,g⟩ := good
  have ht : (t:ℕ)≤u := by omega
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · change P.halt _ _ = true; rw [eq t ht]; exact first.1
  · intro j; change P.halt _ _ ≠ true; rw [eq j (j.isLt.le.trans ht)]; exact first.2 j
  · rwa [eq t ht]

private theorem common_first {P : Rule n m} {ω : Tape n m} {s t : ℕ}
    (hs : firstStop P s ω) (ht : firstStop P t ω) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (ht.2 ⟨s,h⟩ hs.1).elim
  · exact h
  · exact (hs.2 ⟨t,h⟩ ht.1).elim

/-- The average success count at a fixed seed satisfies the sharp dimension
scaling before any stochastic or stopping-time bound is used. -/
theorem capped_success (P : Rule n m) (ε : ℝ) (B : Marks r k → Board n m)
    (D : Marks r k → Fin r → Board n m) (e : Fin r × Fin k ↪ Cell n m)
    (locality : ∀ (M : Marks r k) i v a, a≠e (i,M i) → a≠e (i,v) →
      B M a.1 a.2 = B (update M i v) a.1 a.2)
    (plant : ∀ (M : Marks r k) i a, a≠e (i,M i) → B M a.1 a.2 = D M i a.1 a.2)
    (decode : ∀ M i j p q, Good (D M i) ε p q → Good (D M j) ε p q → i=j)
    (z : ℝ) (u : ℕ) :
    k*(∑ M : Marks r k, ∑ i, (solved P (D M i) ε u).indicator (fun _ => 1) (exactTape (D M i) z)) ≤
      Fintype.card (Marks r k)*(k+2*u) := by
  classical
  let done (M : Marks r k) (i : Fin r) := exactTape (D M i) z ∈ solved P (D M i) ε u
  let seenMark (M : Marks r k) (i : Fin r) := e (i,M i)∈seen P (B M) z u
  have one M : (∑ i : Fin r, (if done M i then 1 else 0) : ℕ) ≤
      1+∑ i, if seenMark M i then 1 else 0 := by
    let G := Finset.univ.filter (fun i => done M i ∧ ¬seenMark M i)
    have unique : G.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      obtain ⟨gi,ni⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨gj,nj⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨s,hs,xi⟩ := solved_reference P _ _ _ (plant M i) z u ni gi
      obtain ⟨t,ht,xj⟩ := solved_reference P _ _ _ (plant M j) z u nj gj
      have st := common_first hs ht
      rw [←st] at xj
      exact decode M i j _ _ xi xj)
    calc
      _ ≤ ∑ i : Fin r, ((if done M i ∧ ¬seenMark M i then 1 else 0) + (if seenMark M i then 1 else 0)) := by
        apply Finset.sum_le_sum; intro i _
        by_cases a : done M i <;> by_cases b : seenMark M i <;> simp [a,b]
      _ ≤ _ := by rw [Finset.sum_add_distrib,Finset.sum_boole]; exact Nat.add_le_add_right unique _
  have total := Nat.mul_le_mul_left k (Finset.sum_le_sum (s:=Finset.univ) fun M _ => one M)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.mul_one,Nat.mul_add] at total
  have discoveries := sum_discoveries P B e locality z u
  change k*(∑ M : Marks r k, ∑ i, if seenMark M i then 1 else 0) ≤ _ at discoveries
  apply (show _ ≤ _ from total).trans
  nlinarith

private theorem capped_probability {c : ℝ≥0} {ε δ : ℝ} {P : Rule n m} (hc : globallyCorrect P c ε δ)
    {A : Board n m} (E : CellLaws A c) (u : ℕ) (small : δ≤1/10) (hd : 0≤δ)
    (cheap : expected P E ≤ ENNReal.ofReal (((u:ℝ)+1)/10)) :
    3/4 ≤ (law E).real (solved P A ε u) := by
  classical
  let late := {ω : Tape n m | ∀ j : Fin (u+1), ¬stops P j ω}
  have cost : late ⊆ {ω | ((u+1:ℕ):ℝ≥0∞) ≤ count P ω} := by
    intro ω h
    unfold count
    classical
    calc
      _ = ∑ t ∈ Finset.range (u+1), if ∀ j : Fin (t+1), ¬stops P j ω then (1:ℝ≥0∞) else 0 := by
        rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun t ht => if_pos (fun (j : Fin (t+1)) =>
          h ⟨j,by have := j.isLt; have := Finset.mem_range.mp ht; omega⟩))]; simp
      _ ≤ _ := ENNReal.sum_le_tsum _
  have bound := (mul_le_mul_left' (measure_mono (μ:=law E) cost) ((u+1:ℕ):ℝ≥0∞)).trans
    ((mul_meas_ge_le_lintegral (measurable_count P) _).trans cheap)
  have l := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one,←measureReal_def,
    ENNReal.toReal_ofReal (by positivity : 0≤((u:ℝ)+1)/10)] at l
  have per := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc A E).2
  rw [ENNReal.toReal_ofReal hd] at per
  have cover : univ ⊆ solved P A ε u ∪ (error P A ε ∪ late) := by
    intro ω _
    by_cases h : ω∈late
    · exact Or.inr (Or.inr h)
    change ¬∀ j : Fin (u+1), ¬stops P j ω at h
    push_neg at h
    obtain ⟨j,hj⟩ := h
    have ex : ∃ t, stops P t ω := ⟨j,hj⟩
    let t := Nat.find ex
    have first : firstStop P t ω := ⟨Nat.find_spec ex,fun a => Nat.find_min ex a.isLt⟩
    have ht := Nat.find_min' ex hj
    by_cases good : Good A ε (P.advice t (atStage P ω t)).1 (P.advice t (atStage P ω t)).2
    · exact Or.inl ⟨⟨t,by have := j.isLt; omega⟩,first,good⟩
    · exact Or.inr (Or.inl ⟨t,first,good⟩)
  have sup := (measureReal_mono (μ:=law E) cover).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at sup
  have lateBound : (law E).real late ≤ 1/10 := by
    have cc : ((u:ℝ≥0∞)+1).toReal = (u:ℝ)+1 := by
      rw [ENNReal.toReal_add (by exact_mod_cast ENNReal.natCast_ne_top u) ENNReal.one_ne_top,
        ENNReal.toReal_one,ENNReal.toReal_natCast]
    rw [cc] at l
    apply (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ)<(u:ℝ)+1)).mp
    linarith
  change (law E).real (error P A ε) ≤ δ at per
  linarith [measureReal_union_le (μ:=law E) (error P A ε) late]

/-- Some planted board requires a linear fraction of all ordinary cells in
expectation, even with exact observations and any private random seed. -/
theorem exists_expensive_plant {c : ℝ≥0} {ε δ : ℝ} {P : Rule n m} (hc : globallyCorrect P c ε δ)
    (hr : 2≤r) (hk : 0<k) (hd : 0≤δ) (small : δ≤1/10) (B : Marks r k → Board n m)
    (D : Marks r k → Fin r → Board n m) (e : Fin r × Fin k ↪ Cell n m)
    (locality : ∀ (M : Marks r k) i v a, a≠e (i,M i) → a≠e (i,v) →
      B M a.1 a.2 = B (update M i v) a.1 a.2)
    (plant : ∀ (M : Marks r k) i a, a≠e (i,M i) → B M a.1 a.2 = D M i a.1 a.2)
    (decode : ∀ M i j p q, Good (D M i) ε p q → Good (D M j) ε p q → i=j) :
    ∃ M i, ENNReal.ofReal ((r:ℝ)*k/256) ≤ expected P (noiseless (D M i) c) := by
  classical
  by_contra! cheap
  let u := r*k/16
  let S (M : Marks r k) (i : Fin r) := exactTape (D M i) ⁻¹' solved P (D M i) ε u
  have sm M i : MeasurableSet (S M i) := (measurable_solved P _ ε u).preimage (measurable_exactTape _)
  have uk : r*k < 16*(u+1) := by dsimp [u]; omega
  have uq : 16*u ≤ r*k := by dsimp [u]; omega
  have enough M i : 3/4 ≤ seedLaw.real (S M i) := by
    rw [Measure.real,←Measure.map_apply (measurable_exactTape _) (measurable_solved P _ ε u),map_exactTape _ c]
    apply capped_probability hc _ u small hd
    apply (cheap M i).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have uc : (r:ℝ)*k < 16*((u:ℝ)+1) := by exact_mod_cast uk
    linarith
  let f (M : Marks r k) (i : Fin r) := (S M i).indicator (fun _ => (1:ℝ))
  have fint M i : Integrable (f M i) seedLaw := (integrable_const _).indicator (sm M i)
  have big : ↑(Fintype.card (Marks r k))*(r:ℝ)*(3/4) ≤ ∑ M, ∑ i, ∫ z, f M i z ∂seedLaw := by
    calc
      _ = ∑ _M : Marks r k, ∑ _i : Fin r, (3/4:ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun M _ => Finset.sum_le_sum (fun i _ => by
        rw [show (∫ z, f M i z ∂seedLaw) = seedLaw.real (S M i) from integral_indicator_one (sm M i)]
        exact enough M i))
  have bound z : (k:ℝ)*(∑ M, ∑ i, f M i z) ≤ Fintype.card (Marks r k)*((k:ℝ)+2*u) := by
    have core := capped_success P ε B D e locality plant decode z u
    have cast := (Nat.cast_le (α:=ℝ)).mpr core
    simpa only [f,S,Set.indicator_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
      Nat.cast_zero,Nat.cast_ofNat,Set.mem_preimage] using cast
  have h := integral_mono (μ:=seedLaw)
    ((integrable_finset_sum _ (fun M _ => integrable_finset_sum _ (fun i _ => fint M i))).const_mul (k:ℝ))
    (integrable_const _) bound
  simp only [integral_const_mul,integral_const,Measure.real,seedLaw,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] at h
  change (k:ℝ)*(∫ z, ∑ M, ∑ i, f M i z ∂seedLaw) ≤ _ at h
  rw [integral_finset_sum _ (fun M _ => integrable_finset_sum _ (fun i _ => fint M i))] at h
  simp_rw [integral_finset_sum _ (fun i _ => fint _ i)] at h
  haveI : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hp : 0<(Fintype.card (Marks r k):ℝ) := by exact_mod_cast Fintype.card_pos
  have scaled := (mul_le_mul_of_nonneg_left big (Nat.cast_nonneg k)).trans h
  have reduced : (k:ℝ)*r*(3/4) ≤ (k:ℝ)+2*u := by
    apply (mul_le_mul_iff_of_pos_right hp).mp
    convert scaled using 1 <;> ring
  have ru : 16*(u:ℝ) ≤ r*k := by exact_mod_cast uq
  have rk := mul_le_mul_of_nonneg_right (show (2:ℝ)≤r by exact_mod_cast hr) (Nat.cast_nonneg k)
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  nlinarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

