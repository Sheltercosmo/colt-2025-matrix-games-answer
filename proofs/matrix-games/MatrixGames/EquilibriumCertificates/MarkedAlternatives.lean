import MatrixGames.EquilibriumCertificates.CellCoverageLowerBounds

/-! # Marking cells in an adaptive experiment

A change supported on marked cells can affect the observed record only after
the first visit to a mark. The coupling retains the actual target cell laws.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators NNReal

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

private def replacement (E : CellLaws A c) (B : Fin n → Fin m → ℝ) (S : Finset (Cell n m))
    (h : ∀ a : Cell n m, a ∉ S → A a.1 a.2 = B a.1 a.2) : CellLaws B c where
  marginal a := if a ∈ S then (noiseless B c).marginal a else E.marginal a
  probability a := by split <;> first | apply CellLaws.probability
  mean a := by split
               · apply CellLaws.mean
               · rw [E.mean, h _ (by assumption)]
  proxy a := by split
                · apply CellLaws.proxy
                · rw [← h _ (by assumption)]; apply CellLaws.proxy

private def overwrite (B : Fin n → Fin m → ℝ) (S : Finset (Cell n m)) (ω : Tape n m) :
    Tape n m
  | none => ω none
  | some (t,a) => if a ∈ S then B a.1 a.2 else ω (some (t,a))

private theorem measurable_overwrite (B : Fin n → Fin m → ℝ) (S : Finset (Cell n m)) :
    Measurable (overwrite B S) := by
  refine measurable_pi_lambda _ fun j => ?_
  cases j with
  | none => exact measurable_pi_apply _
  | some x =>
    by_cases h : x.2 ∈ S
    · simp [overwrite,h,measurable_const]
    · simpa [overwrite,h] using (measurable_pi_apply (some x) : Measurable (fun ω : Tape n m => ω (some x)))

private theorem overwrite_law (E : CellLaws A c) (B : Fin n → Fin m → ℝ) (S : Finset (Cell n m))
    (h : ∀ a : Cell n m, a ∉ S → A a.1 a.2 = B a.1 a.2) :
    (law E).map (overwrite B S) = law (replacement E B S h) := by
  let f : Index n m → ℝ → ℝ := fun u x => match u with
    | none => x
    | some (_,a) => if a ∈ S then B a.1 a.2 else x
  have hf i : Measurable (f i) := by
    cases i with
    | none => exact measurable_id
    | some x =>
      by_cases hh : x.2 ∈ S
      · simp [f, hh, measurable_const]
      · simpa only [f, if_neg hh] using (measurable_id : Measurable (id : ℝ → ℝ))
  have hid i : (distribution E i).map (f i) = distribution (replacement E B S h) i := by
    cases i with
    | none => exact Measure.map_id
    | some x =>
      by_cases hh : x.2 ∈ S
      · haveI := E.probability x.2
        simp [f, hh, distribution, replacement, noiseless, Measure.map_const]
      · simp [f, hh, distribution, replacement]
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_overwrite B S) (MeasurableSet.pi s.countable_toSet ht)]
  have he : overwrite B S ⁻¹' pi (s:Set (Index n m)) t = pi (s:Set (Index n m)) (fun i => f i ⁻¹' t i) := by
    ext ω; constructor <;> intro hω i hi
    all_goals
      have hh := hω i hi
      cases i <;> exact hh
  rw [he, law, Measure.infinitePi_pi _ (fun i hi => hf i (ht i hi))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←hid i, Measure.map_apply (hf i) (ht i hi)]

noncomputable def cellNumber (n m : ℕ) := Fintype.equivFin (Cell n m)

private def markedHits (P : Rule n m) (S : Finset (Cell n m)) : Set (Tape n m) :=
  ⋃ a ∈ S, hits P (cellNumber n m) (cellNumber n m a)

private theorem free_prefix (P : Rule n m) (B : Fin n → Fin m → ℝ) (S : Finset (Cell n m))
    (ω : Tape n m) (t : ℕ)
    (h : ∀ s<t, P.cell s (atStage P ω s) ∉ S) :
    atStage P ω t = atStage P (overwrite B S ω) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    have hh := congrArg Prod.snd he
    change history P ω t = history P (overwrite B S ω) t at hh
    refine Prod.ext rfl ?_
    change Function.update (history P ω t) t (ω (some (t, P.cell t (atStage P ω t)))) =
      Function.update (history P (overwrite B S ω) t) t
        (overwrite B S ω (some (t,P.cell t (atStage P (overwrite B S ω) t))))
    rw [←he,hh]
    simp [overwrite, h t t.lt_succ_self]

/-- On any target observation law, the probability of returning an answer
invalid for a marked alternative is bounded by its global error plus the
probability of visiting a changed cell. -/
theorem marked_alternative_bound {P : Rule n m} {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (E : CellLaws A c) (B : Fin n → Fin m → ℝ) (S : Finset (Cell n m))
    (h : ∀ a : Cell n m, a ∉ S → A a.1 a.2 = B a.1 a.2) :
    law E (error P B ε) ≤ ENNReal.ofReal δ +
      ∑ a ∈ S, law E (hits P (cellNumber n m) (cellNumber n m a)) := by
  have sub : error P B ε ⊆ (overwrite B S ⁻¹' error P B ε) ∪ markedHits P S := by
    rintro ω ⟨t, ht, bad⟩
    by_cases hh : ω ∈ markedHits P S
    · exact Or.inr hh
    left
    have av s (hs : s<t) : P.cell s (atStage P ω s) ∉ S := by
      intro hm
      apply hh
      simp only [markedHits, mem_iUnion]
      exact ⟨_,hm,s,fun k => ht.2 ⟨k, by omega⟩,rfl⟩
    have he s (hs : s≤t) := free_prefix P B S ω s fun r hr => av r (lt_of_lt_of_le hr hs)
    refine ⟨t, ⟨?_,?_⟩, ?_⟩
    · change P.halt t _ = true; rw [← he t le_rfl]; exact ht.1
    · intro k; change ¬P.halt k _ = true; rw [← he k k.isLt.le]; exact ht.2 k
    · rwa [← he t le_rfl]
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [← Measure.map_apply (measurable_overwrite B S) (measurable_error P B ε), overwrite_law E B S h]
    exact (hc B (replacement E B S h)).2
  · exact measure_biUnion_finset_le _ _

/-- Averaging the coupling over a finite prior. If a cell is marked with
probability at most `ρ`, the extra error probability is at most `ρ` times
the expected number of target queries. No independence between marks is
required. -/
theorem averaged_marked_alternative_bound {Θ : Type*} [Fintype Θ] {P : Rule n m} {ε δ : ℝ}
    (hc : globallyCorrect P c ε δ) (E : CellLaws A c)
    (π : Θ → ℝ≥0∞) (hπ : ∑ θ, π θ = 1)
    (B : Θ → Fin n → Fin m → ℝ) (S : Θ → Finset (Cell n m))
    (h : ∀ θ (a : Cell n m), a ∉ S θ → A a.1 a.2 = B θ a.1 a.2)
    (ρ : ℝ≥0∞) (hρ : ∀ a, (∑ θ, if a ∈ S θ then π θ else 0) ≤ ρ) :
    (∑ θ, π θ * law E (error P (B θ) ε)) ≤ ENNReal.ofReal δ + ρ * expected P E := by
  classical
  let visit (a : Cell n m) := law E (hits P (cellNumber n m) (cellNumber n m a))
  have total : ∑ a, visit a ≤ expected P E := by
    have he : ∑ a, visit a = ∑ i, law E (hits P (cellNumber n m) i) :=
      Fintype.sum_equiv (cellNumber n m) _ _ (fun _ => rfl)
    rw [he]; exact sum_hit_probabilities_le_expected P _ E
  have he θ : π θ * (∑ a ∈ S θ, visit a) =
      ∑ a, (if a ∈ S θ then π θ else 0) * visit a := by
    rw [Finset.mul_sum]
    simp [ite_mul, ← Finset.sum_filter]
  calc
    _ ≤ ∑ θ, π θ * (ENNReal.ofReal δ + ∑ a ∈ S θ, visit a) :=
      Finset.sum_le_sum fun θ _ => mul_le_mul_left' (marked_alternative_bound hc E (B θ) (S θ) (h θ)) _
    _ = ENNReal.ofReal δ + ∑ a, (∑ θ, if a ∈ S θ then π θ else 0) * visit a := by
      simp_rw [mul_add, Finset.sum_add_distrib, he]
      rw [← Finset.sum_mul, hπ, one_mul, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ENNReal.ofReal δ + ∑ a, ρ * visit a :=
      add_le_add_left (Finset.sum_le_sum fun a _ => mul_le_mul_right' (hρ a) _) _
    _ ≤ _ := by rw [← Finset.mul_sum]; exact add_le_add_left (mul_le_mul_left' total _) _

/-- Every family of cells supporting two alternatives with disjoint correct
answers must be visited, under any admissible law at the original board. -/
theorem group_hit_probability {P : Rule n m} {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (E : CellLaws A c) {d : ℕ} (key : Cell n m → Fin d) (i : Fin d)
    (B₁ B₂ : Fin n → Fin m → ℝ)
    (agree₁ : ∀ a : Cell n m, key a ≠ i → A a.1 a.2 = B₁ a.1 a.2)
    (agree₂ : ∀ a : Cell n m, key a ≠ i → A a.1 a.2 = B₂ a.1 a.2)
    (incompatible : ∀ p q, Good B₁ ε p q → ¬ Good B₂ ε p q) :
    1 - 2 * ENNReal.ofReal δ ≤ law E (hits P key i) := by
  classical
  let S := Finset.univ.filter (fun a => key a=i)
  let F (B : Fin n → Fin m → ℝ) := overwrite B S ⁻¹' error P B ε
  have err (B) (hag : ∀ a : Cell n m, key a ≠ i → A a.1 a.2 = B a.1 a.2) :
      law E (F B) ≤ ENNReal.ofReal δ := by
    have h (a : Cell n m) (ha : a∉S) : A a.1 a.2 = B a.1 a.2 := hag a (by simpa [S] using ha)
    rw [show F B=overwrite B S ⁻¹' error P B ε from rfl,←Measure.map_apply
      (measurable_overwrite B S) (measurable_error P B ε), overwrite_law E B S h]
    exact (hc _ _).2
  let H := hits P key i
  have all : ∀ᵐ ω ∂law E, ω ∈ (F B₁ ∪ F B₂) ∪ H := by
    filter_upwards [(hc A E).1] with ω hω
    by_cases hit : ω∈H
    · exact Or.inr hit
    left
    let t := Nat.find hω
    have first : firstStop P t ω := ⟨Nat.find_spec hω,fun j => Nat.find_min hω j.isLt⟩
    have free s (hs : s<t) : P.cell s (atStage P ω s)∉S := by
      intro hmem
      apply hit
      exact ⟨s,fun j => first.2 ⟨j,by have := j.isLt; omega⟩,by simpa [S] using hmem⟩
    let x := P.advice t (atStage P ω t)
    have transfer (B) (bad : ¬ Good B ε x.1 x.2) : ω∈F B := by
      have eq s (hs : s≤t) := free_prefix P B S ω s (fun r hr => free r (lt_of_lt_of_le hr hs))
      refine ⟨t,⟨?_,?_⟩,?_⟩
      · change P.halt t _ = true; rw [←eq t le_rfl]; exact first.1
      · intro j; change ¬ P.halt j _ = true; rw [←eq j j.isLt.le]; exact first.2 j
      · rwa [←eq t le_rfl]
    by_cases good : Good B₁ ε x.1 x.2
    · exact Or.inr (transfer _ (incompatible _ _ good))
    · exact Or.inl (transfer _ good)
  have full : law E ((F B₁ ∪ F B₂) ∪ H) = 1 := by
    rw [←measure_univ (μ:=law E)]
    exact measure_congr (ae_eq_univ.mpr all)
  apply tsub_le_iff_right.mpr
  rw [add_comm,two_mul]
  calc
    _ = _ := full.symm
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add_right
      ((measure_union_le _ _).trans (add_le_add (err _ agree₁) (err _ agree₂))) _)

theorem expected_ge_rows [Nontrivial (Fin n)] {P : Rule n m} {ε δ : ℝ}
    (hc : globallyCorrect P c ε δ) (hε : 0<ε) (E : CellLaws A c) :
    n * (1-2*ENNReal.ofReal δ) ≤ expected P E := by
  calc
    _ = ∑ _i : Fin n, (1-2*ENNReal.ofReal δ) := by simp
    _ ≤ ∑ i, law E (hits P Prod.fst i) := by
      apply Finset.sum_le_sum; intro i _
      obtain ⟨j,hj⟩ := exists_ne i
      obtain ⟨B,D,hB,hD,hi⟩ := row_alternatives A hε i j hj
      exact group_hit_probability hc E Prod.fst i B D hB hD hi
    _ ≤ _ := sum_hit_probabilities_le_expected P Prod.fst E

theorem expected_ge_columns [Nontrivial (Fin m)] {P : Rule n m} {ε δ : ℝ}
    (hc : globallyCorrect P c ε δ) (hε : 0<ε) (E : CellLaws A c) :
    m * (1-2*ENNReal.ofReal δ) ≤ expected P E := by
  calc
    _ = ∑ _j : Fin m, (1-2*ENNReal.ofReal δ) := by simp
    _ ≤ ∑ j, law E (hits P Prod.snd j) := by
      apply Finset.sum_le_sum; intro j _
      obtain ⟨i,hi⟩ := exists_ne j
      obtain ⟨B,D,hB,hD,h⟩ := row_alternatives (dual A) hε j i hi
      apply group_hit_probability hc E Prod.snd j (dual B) (dual D)
      · intro a ha; have := hB (a.2,a.1) ha
        change -A a.1 a.2 = _ at this; dsimp [dual]; linarith
      · intro a ha; have := hD (a.2,a.1) ha
        change -A a.1 a.2 = _ at this; dsimp [dual]; linarith
      · intro p q hb hd
        exact h q p (by simpa only [dual_dual] using good_dual hb)
          (by simpa only [dual_dual] using good_dual hd)
    _ ≤ _ := sum_hit_probabilities_le_expected P Prod.snd E

/-- Changing only one group of cells charges one hit event, independently of
the group's cardinality or of the target observation laws. -/
theorem grouped_alternative_error_bound {P : Rule n m} {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (E : CellLaws A c) {d : ℕ} (key : Cell n m → Fin d) (i : Fin d)
    (B : Fin n → Fin m → ℝ) (agree : ∀ a : Cell n m, key a ≠ i → A a.1 a.2 = B a.1 a.2) :
    law E (error P B ε) ≤ ENNReal.ofReal δ + law E (hits P key i) := by
  let S := Finset.univ.filter (fun a => key a=i)
  have hag (a : Cell n m) (ha : a∉S) : A a.1 a.2 = B a.1 a.2 := agree a (by simpa [S] using ha)
  have sub : error P B ε ⊆ (overwrite B S ⁻¹' error P B ε) ∪ hits P key i := by
    rintro ω ⟨t,ht,bad⟩
    by_cases h : ω∈hits P key i
    · exact Or.inr h
    left
    have av s (hs : s<t) : P.cell s (atStage P ω s)∉S := by
      intro hm
      exact h ⟨s,fun j => ht.2 ⟨j,by have := j.isLt; omega⟩,by simpa [S] using hm⟩
    have eq s (hs : s≤t) := free_prefix P B S ω s (fun u hu => av u (lt_of_lt_of_le hu hs))
    refine ⟨t,⟨?_,?_⟩,?_⟩
    · change P.halt t _ = true; rw [←eq t le_rfl]; exact ht.1
    · intro j; change ¬P.halt j _ = true; rw [←eq j j.isLt.le]; exact ht.2 j
    · rwa [←eq t le_rfl]
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  rw [←Measure.map_apply (measurable_overwrite B S) (measurable_error P B ε),overwrite_law E B S hag]
  exact (hc _ _).2

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
