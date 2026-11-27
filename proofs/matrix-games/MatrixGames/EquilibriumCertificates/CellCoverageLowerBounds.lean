import MatrixGames.EquilibriumCertificates.ObservationLowerBounds

/-! # Coverage lower bounds for adaptive entry observations

The same private seed couples a noiseless target with two alternatives that
differ only in a prescribed group of cells. A run which stops before visiting
the group returns the same answer in all three experiments.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators NNReal

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}
abbrev seedLaw : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

def exactTape (A : Fin n → Fin m → ℝ) (z : ℝ) : Tape n m
  | none => z
  | some (_,a) => A a.1 a.2

theorem measurable_exactTape (B : Fin n → Fin m → ℝ) : Measurable (exactTape B) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | none => exact measurable_id
  | some a => exact measurable_const

theorem map_exactTape (B : Fin n → Fin m → ℝ) (c : ℝ≥0) :
    seedLaw.map (exactTape B) = law (noiseless B c) := by
  let E := noiseless B c
  have hseed : seedLaw = (law E).map (fun ω => ω none) := (marginal_map E none).symm
  rw [hseed, Measure.map_map (measurable_exactTape _) (measurable_pi_apply _)]
  change (law E).map (fun ω => exactTape B (ω none)) = law E
  conv_rhs => rw [← Measure.map_id (μ:=law E)]
  apply Measure.map_congr
  have hval (s : ℕ × Cell n m) : ∀ᵐ ω ∂law E, ω (some s) = B s.2.1 s.2.2 := by
    have ht : ∀ᵐ z ∂(law E).map (fun ω => ω (some s)), z = B s.2.1 s.2.2 := by
      rw [marginal_map]
      simp [E, distribution, noiseless]
    exact (ae_map_iff (measurable_pi_apply (some s)).aemeasurable (measurableSet_singleton _)).mp ht
  filter_upwards [ae_all_iff.mpr hval] with ω hω
  funext j
  cases j with
  | none => rfl
  | some s => exact (hω s).symm

private theorem measurable_good {B : Fin n → Fin m → ℝ} {ε : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Fin n → ℝ} {q : Ω → Fin m → ℝ}
    (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {z | Good B ε (p z) (q z)} := by
  simp only [Good, IsStrategy, setOf_and, setOf_forall]
  refine ((MeasurableSet.iInter fun i => measurableSet_le measurable_const (hp.eval (a:=i))).inter
    (show MeasurableSet {z | ∑ i, p z i = 1} from
      (show Measurable (fun z => ∑ i, p z i) by fun_prop) (measurableSet_singleton 1))).inter ?_
  refine (((MeasurableSet.iInter fun j => measurableSet_le measurable_const (hq.eval (a:=j))).inter
    (show MeasurableSet {z | ∑ j, q z j = 1} from
      (show Measurable (fun z => ∑ j, q z j) by fun_prop) (measurableSet_singleton 1)))).inter ?_
  unfold baseline rowPay colPay
  exact (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const)

theorem measurable_error (P : Rule n m) (B : Fin n → Fin m → ℝ) (ε : ℝ) :
    MeasurableSet (error P B ε) := by
  unfold error firstStop
  simp only [setOf_exists, setOf_and, setOf_forall]
  apply MeasurableSet.iUnion
  intro t
  exact ((stops_measurable P _).inter (MeasurableSet.iInter fun j => (stops_measurable P _).compl)).inter
    (measurable_good (((P.advice_m t).comp (measurable_atStage P t)).fst)
      (((P.advice_m t).comp (measurable_atStage P t)).snd)).compl

private def active (P : Rule n m) (ω : Tape n m) (t : ℕ) := ∀ j : Fin (t+1), ¬stops P j ω

def hits {d : ℕ} (P : Rule n m) (key : Cell n m → Fin d) (i : Fin d) : Set (Tape n m) :=
  {ω | ∃ t, active P ω t ∧ key (P.cell t (atStage P ω t)) = i}

theorem measurable_hits {d : ℕ} (P : Rule n m) (key : Cell n m → Fin d) (i : Fin d) :
    MeasurableSet (hits P key i) := by
  unfold hits active
  simp only [setOf_exists, setOf_and, setOf_forall]
  apply MeasurableSet.iUnion
  intro t
  exact (MeasurableSet.iInter fun j => (stops_measurable P _).compl).inter
    (((measurable_of_finite key).comp ((P.cell_m t).comp (measurable_atStage P t))) (measurableSet_singleton i))

private theorem exact_record_eq {d : ℕ} (P : Rule n m) (key : Cell n m → Fin d) (i : Fin d)
    (A B : Fin n → Fin m → ℝ) (hag : ∀ (a : Cell n m), key a ≠ i → A a.1 a.2 = B a.1 a.2)
    (z : ℝ) (t : ℕ)
    (h : ∀ s<t, key (P.cell s (atStage P (exactTape A z) s)) ≠ i) :
    atStage P (exactTape A z) t = atStage P (exactTape B z) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    have hh := congrArg Prod.snd he
    change history P (exactTape A z) t = history P (exactTape B z) t at hh
    refine Prod.ext rfl ?_
    change Function.update (history P (exactTape A z) t) t
      (A (P.cell t (atStage P (exactTape A z) t)).1 (P.cell t (atStage P (exactTape A z) t)).2) =
      Function.update (history P (exactTape B z) t) t
      (B (P.cell t (atStage P (exactTape B z) t)).1 (P.cell t (atStage P (exactTape B z) t)).2)
    rw [hh, hag _ (h t t.lt_succ_self), he]

private theorem error_transfer {d : ℕ} (P : Rule n m) (key : Cell n m → Fin d) (i : Fin d)
    (A B : Fin n → Fin m → ℝ) (hag : ∀ (a : Cell n m), key a ≠ i → A a.1 a.2 = B a.1 a.2)
    (z : ℝ) {ε : ℝ} {t : ℕ} (ht : firstStop P t (exactTape A z))
    (hn : exactTape A z ∉ hits P key i)
    (hb : ¬Good B ε (P.advice t (atStage P (exactTape A z) t)).1
                   (P.advice t (atStage P (exactTape A z) t)).2) : exactTape B z ∈ error P B ε := by
  have av : ∀ s<t, key (P.cell s (atStage P (exactTape A z) s)) ≠ i := by
    intro s hs h
    apply hn
    exact ⟨s, fun j => ht.2 ⟨j, by omega⟩, h⟩
  have he s (hs : s≤t) := exact_record_eq P key i A B hag z s (fun l hl => av l (lt_of_lt_of_le hl hs))
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · change P.halt t _ = true
    rw [← he t le_rfl]
    exact ht.1
  · intro j
    change ¬P.halt j _ = true
    rw [← he j j.isLt.le]
    exact ht.2 j
  · rwa [← he t le_rfl]

theorem hit_probability_lower {d : ℕ} (P : Rule n m) (key : Cell n m → Fin d) (i : Fin d)
    (A B₁ B₂ : Fin n → Fin m → ℝ) {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (h₁ : ∀ (a : Cell n m), key a ≠ i → A a.1 a.2 = B₁ a.1 a.2)
    (h₂ : ∀ (a : Cell n m), key a ≠ i → A a.1 a.2 = B₂ a.1 a.2)
    (disj : ∀ p q, Good B₁ ε p q → ¬Good B₂ ε p q) :
    1 - 2 * ENNReal.ofReal δ ≤ law (noiseless A c) (hits P key i) := by
  classical
  have hs : MeasurableSet {ω | ∃ t, stops P t ω} := by
    rw [setOf_exists]; exact MeasurableSet.iUnion (stops_measurable P)
  have term : ∀ᵐ z ∂seedLaw, ∃ t, stops P t (exactTape A z) := by
    apply (ae_map_iff (measurable_exactTape A).aemeasurable hs).mp
    rw [map_exactTape A c]
    exact (hc A (noiseless A c)).1
  let H := exactTape A ⁻¹' hits P key i
  let E₁ := exactTape B₁ ⁻¹' error P B₁ ε
  let E₂ := exactTape B₂ ⁻¹' error P B₂ ε
  have hcover : ∀ᵐ z ∂seedLaw, z ∈ (univ : Set ℝ) → z ∈ H ∪ (E₁ ∪ E₂) := by
    filter_upwards [term] with z hz
    intro _
    by_cases hn : exactTape A z ∈ hits P key i
    · exact Or.inl hn
    right
    let t := Nat.find hz
    have ht : firstStop P t (exactTape A z) := ⟨Nat.find_spec hz,
      fun j => Nat.find_min hz j.isLt⟩
    by_cases hg : Good B₁ ε (P.advice t (atStage P (exactTape A z) t)).1
                           (P.advice t (atStage P (exactTape A z) t)).2
    · exact Or.inr (error_transfer P key i A B₂ h₂ z ht hn (disj _ _ hg))
    · exact Or.inl (error_transfer P key i A B₁ h₁ z ht hn hg)
  have per (B : Fin n → Fin m → ℝ) :
      seedLaw (exactTape B ⁻¹' error P B ε) ≤ ENNReal.ofReal δ := by
    rw [← Measure.map_apply (measurable_exactTape B) (measurable_error P B ε), map_exactTape B c]
    exact (hc B (noiseless B c)).2
  have probH : seedLaw H = (law (noiseless A c)) (hits P key i) := by
    rw [← map_exactTape A c, Measure.map_apply (measurable_exactTape A) (measurable_hits P key i)]
  apply tsub_le_iff_right.mpr
  calc
    1 = seedLaw univ := by simp [seedLaw]
    _ ≤ _ := measure_mono_ae hcover
    _ ≤ seedLaw H + (seedLaw E₁ + seedLaw E₂) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by rw [probH, two_mul]; exact add_le_add_left (add_le_add (per B₁) (per B₂)) _

private theorem sum_hits_le_count {d : ℕ} (P : Rule n m) (key : Cell n m → Fin d)
    (ω : Tape n m) :
    (∑ i, (hits P key i).indicator (fun _ => (1:ℝ≥0∞)) ω) ≤ count P ω := by
  classical
  let f (i : Fin d) (t : ℕ) : ℝ≥0∞ :=
    if active P ω t ∧ key (P.cell t (atStage P ω t)) = i then 1 else 0
  calc
    _ ≤ ∑ i, ∑' t, f i t := by
      apply Finset.sum_le_sum; intro i _
      by_cases h : ω ∈ hits P key i
      · rw [indicator_of_mem h]
        obtain ⟨t, ht⟩ := h
        exact (show (1 : ℝ≥0∞) = f i t by simp [f, ht]).le.trans (ENNReal.le_tsum t)
      · simp [indicator_of_not_mem h]
    _ = ∑' t, ∑ i, f i t := by simp only [← tsum_fintype, ENNReal.tsum_comm (f:=f)]
    _ = _ := by
      apply tsum_congr
      intro t
      by_cases h : active P ω t
      · have h' : ∀ j : Fin (t+1), ¬stops P j ω := h
        simp [f, h, h']
      · have h' : ¬∀ j : Fin (t+1), ¬stops P j ω := h
        simp [f, h, h']

theorem sum_hit_probabilities_le_expected {d : ℕ} (P : Rule n m) (key : Cell n m → Fin d)
    (E : CellLaws A c) : (∑ i, law E (hits P key i)) ≤ expected P E := by
  calc
    _ = ∑ i, ∫⁻ ω, (hits P key i).indicator (fun _ => (1:ℝ≥0∞)) ω ∂law E := by
      apply Finset.sum_congr rfl; intro i _
      rw [lintegral_indicator (measurable_hits P key i)]
      simp
    _ = _ := (lintegral_finset_sum _ fun i _ => measurable_const.indicator
      (measurable_hits P key i)).symm
    _ ≤ _ := lintegral_mono (sum_hits_le_count P key)

private theorem abs_weighted_le {I : Type*} [Fintype I] {w : I → ℝ}
    (hw : IsStrategy w) (f : I → ℝ) (r : ℝ) (hr : ∀ i, |f i| ≤ r) :
    |∑ i, w i * f i| ≤ r := calc
  _ ≤ ∑ i, |w i*f i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ i, w i*r := Finset.sum_le_sum fun i _ => by
    rw [abs_mul, abs_of_nonneg (hw.1 i)]; exact mul_le_mul_of_nonneg_left (hr i) (hw.1 i)
  _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- Deterministic stability of both regrets for an arbitrary recommended pair. -/
theorem good_under_entrywise_error {B D : Fin n → Fin m → ℝ} {p : Fin n → ℝ} {q : Fin m → ℝ}
    {ε r : ℝ} (h : Good B ε p q) (herr : ∀ i j, |D i j - B i j| ≤ r) :
    Good D (ε + 2*r) p q := by
  have hr i : |rowPay D q i - rowPay B q i| ≤ r := by
    simpa only [rowPay, mul_sub, Finset.sum_sub_distrib, mul_comm (q _) (D i _),
      mul_comm (q _) (B i _)] using abs_weighted_le h.2.1 (fun j => D i j - B i j) r (herr i)
  have hh j : |colPay D p j - colPay B p j| ≤ r := by
    simpa only [colPay, mul_sub, Finset.sum_sub_distrib] using
      abs_weighted_le h.1 (fun i => D i j - B i j) r (fun i => herr i j)
  have hu : |baseline D p q - baseline B p q| ≤ r := by
    simpa only [baseline, mul_sub, Finset.sum_sub_distrib] using
      abs_weighted_le h.1 (fun i => rowPay D q i - rowPay B q i) r hr
  refine ⟨h.1,h.2.1,fun i => ?_,fun j => ?_⟩
  · linarith [(abs_le.mp (hr i)).2, (abs_le.mp hu).1, h.2.2.1 i]
  · linarith [(abs_le.mp (hh j)).1, (abs_le.mp hu).2, h.2.2.2 j]

/-- Two explicit alternatives agreeing with the specified target outside the
chosen row require incompatible answers. -/
theorem row_alternatives (A : Fin n → Fin m → ℝ) {ε : ℝ} (hε : 0<ε)
    (i : Fin n) (j : Fin n) (hij : j ≠ i) :
    ∃ B₁ B₂ : Fin n → Fin m → ℝ,
      (∀ a : Cell n m, a.1 ≠ i → A a.1 a.2 = B₁ a.1 a.2) ∧
      (∀ a : Cell n m, a.1 ≠ i → A a.1 a.2 = B₂ a.1 a.2) ∧
      ∀ p q, Good B₁ ε p q → ¬Good B₂ ε p q := by
  let r := ∑ a : Cell n m, |A a.1 a.2|
  have hbound (k : Fin n) (l : Fin m) : |A k l| ≤ r :=
    Finset.single_le_sum (fun (a : Cell n m) _ => abs_nonneg (A a.1 a.2)) (Finset.mem_univ (k,l))
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let e := ε+2*r
  have he : 0 < e := by dsimp [e]; linarith
  let B (g : ℝ) (k : Fin n) (l : Fin m) := A k l + premium i g k l
  have hag g (a : Cell n m) (hh : a.1 ≠ i) : A a.1 a.2 = B g a.1 a.2 := by simp [B,premium,hh]
  have close g (k : Fin n) (l : Fin m) : |premium i g k l - B g k l| ≤ r := by
    rw [show premium i g k l - B g k l = -A k l by dsimp [B]; ring, abs_neg]
    exact hbound k l
  refine ⟨B (4*e), B (-(4*e)), hag _, hag _, ?_⟩
  intro p q h₁ h₂
  exact not_lt_of_ge (good_negative_premium he hij (good_under_entrywise_error h₂ (close _)))
    (good_positive_premium he i (good_under_entrywise_error h₁ (close _)))

def dual (B : Fin n → Fin m → ℝ) (j : Fin m) (i : Fin n) := - B i j

theorem dual_dual (B : Fin n → Fin m → ℝ) : dual (dual B) = B := by
  funext i j; exact neg_neg _

theorem good_dual {B : Fin n → Fin m → ℝ} {p : Fin n → ℝ} {q : Fin m → ℝ}
    {ε : ℝ} (h : Good B ε p q) : Good (dual B) ε q p := by
  have hr j : rowPay (dual B) p j = -colPay B p j := by
    simp [rowPay,colPay,dual,neg_mul,mul_comm]
  have hc i : colPay (dual B) q i = -rowPay B q i := by
    simp [rowPay,colPay,dual,mul_neg,mul_comm]
  have hu : baseline (dual B) q p = - baseline B p q := by
    unfold baseline
    simp_rw [hr, mul_neg, Finset.sum_neg_distrib, mul_comm (q _) (colPay B p _)]
    rw [expectedPay_comm]
  refine ⟨h.2.1, h.1, fun j => ?_, fun i => ?_⟩
  · rw [hr,hu]; linarith [h.2.2.2 j]
  · rw [hc,hu]; linarith [h.2.2.1 i]

theorem expected_noiseless_ge_rows [Nontrivial (Fin n)] {ε δ : ℝ} {P : Rule n m}
    (hc : globallyCorrect P c ε δ) (hε : 0<ε) (A : Fin n → Fin m → ℝ) :
    n * (1-2*ENNReal.ofReal δ) ≤ expected P (noiseless A c) := by
  let E := noiseless A c
  calc
    _ = ∑ _i : Fin n, (1-2*ENNReal.ofReal δ) := by simp
    _ ≤ ∑ i, law E (hits P Prod.fst i) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨j, hij⟩ := exists_ne i
      obtain ⟨B₁,B₂,h₁,h₂,hd⟩ := row_alternatives A hε i j hij
      exact hit_probability_lower P Prod.fst i A B₁ B₂ hc h₁ h₂ hd
    _ ≤ _ := sum_hit_probabilities_le_expected P Prod.fst E

theorem expected_noiseless_ge_columns [Nontrivial (Fin m)] {ε δ : ℝ} {P : Rule n m}
    (hc : globallyCorrect P c ε δ) (hε : 0<ε) (A : Fin n → Fin m → ℝ) :
    m * (1-2*ENNReal.ofReal δ) ≤ expected P (noiseless A c) := by
  let E := noiseless A c
  calc
    _ = ∑ _j : Fin m, (1-2*ENNReal.ofReal δ) := by simp
    _ ≤ ∑ j, law E (hits P Prod.snd j) := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨k, hkj⟩ := exists_ne j
      obtain ⟨B₁,B₂,h₁,h₂,hd⟩ := row_alternatives (dual A) hε j k hkj
      apply hit_probability_lower P Prod.snd j A (dual B₁) (dual B₂) hc
      · intro a ha
        have := h₁ (a.2,a.1) ha
        change -A a.1 a.2 = B₁ a.2 a.1 at this
        dsimp [dual]; linarith
      · intro a ha
        have := h₂ (a.2,a.1) ha
        change -A a.1 a.2 = B₂ a.2 a.1 at this
        dsimp [dual]; linarith
      · intro p q g₁ g₂
        apply hd q p
        · simpa only [dual_dual] using good_dual g₁
        · simpa only [dual_dual] using good_dual g₂
    _ ≤ _ := sum_hit_probabilities_le_expected P Prod.snd E

/-- The operational pointwise expected complexity pays for a linear number
of distinct actions even with noiseless observations on the target matrix. -/
theorem pointwise_ge_action_coverage [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    (A : Fin n → Fin m → ℝ) {ε δ : ℝ} (hε : 0 < ε) :
    max (n : ℝ≥0∞) m * (1-2*ENNReal.ofReal δ) ≤ pointwise A c ε δ := by
  apply le_iInf
  intro P
  refine le_trans ?_ (le_iSup (fun E : CellLaws A c => expected P.1 E) (noiseless A c))
  rcases le_total (n : ℝ≥0∞) m with h|h
  · rw [max_eq_right h]; exact expected_noiseless_ge_columns P.2 hε A
  · rw [max_eq_left h]; exact expected_noiseless_ge_rows P.2 hε A

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
