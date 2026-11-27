import MatrixGames.EquilibriumCertificates.DualObservationExperiment

/-!
# Action coverage at every confidence level

A modification of two rows can force the returned column mass on a chosen
coordinate into an arbitrarily small interval. Choosing its center outside the
atoms of the baseline output law shows that each disjoint pair of rows must
be inspected with probability at least the required success probability.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

private def pairBoard (r s : Fin n) (j₀ : Fin m) (a h : ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  (if i=r then h*(2+((if j=j₀ then 1 else 0)-a)) else 0) +
  (if i=s then h*(2-((if j=j₀ then 1 else 0)-a)) else 0)

/-- The two distinguished row payoffs are opposite affine functions of the
reported mass. A mixture of two columns bounds the baseline by their common
value at the crossing, up to one regret tolerance. -/
private theorem pairBoard_forces {r s : Fin n} (hrs : r≠s) {j₀ j₁ : Fin m} (hj : j₁≠j₀)
    {a h e : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hh : 0≤h) {p : Fin n→ℝ} {q : Fin m→ℝ}
    (g : Good (pairBoard r s j₀ a h) e p q) :
    h*|q j₀-a| ≤ 2*e := by
  classical
  let B := pairBoard r s j₀ a h
  have rm : rowPay B q r = 2*h+h*(q j₀-a) := by
    unfold rowPay
    simp only [B,pairBoard,if_pos rfl,if_neg hrs,add_zero]
    calc
      _ = ∑ j, (h*(2-a)*q j + (if j=j₀ then h*q j else 0)) := by
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,g.2.1.2]; simp; ring
  have sm : rowPay B q s = 2*h-h*(q j₀-a) := by
    unfold rowPay
    simp only [B,pairBoard,if_pos rfl,if_neg (Ne.symm hrs),zero_add]
    calc
      _ = ∑ j, (h*(2+a)*q j - (if j=j₀ then h*q j else 0)) := by
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      _ = _ := by rw [Finset.sum_sub_distrib,←Finset.mul_sum,g.2.1.2]; simp; ring
  have col j : colPay B p j =
      p r*(h*(2+((if j=j₀ then 1 else 0)-a))) + p s*(h*(2-((if j=j₀ then 1 else 0)-a))) := by
    simp [B,colPay,pairBoard,mul_add,mul_ite,Finset.sum_add_distrib]
  have mix : a * colPay B p j₀ + (1-a) * colPay B p j₁ = (p r+p s)*(2*h) := by
    rw [col,col]; simp [hj]; ring
  have mass : p r+p s ≤ 1 := by
    rw [←g.1.2]
    have hs : ({r,s} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    simpa [hrs] using Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => g.1.1 i)
  have bound : baseline B p q ≤ 2*h+e := by
    have t₀ := mul_le_mul_of_nonneg_left (g.2.2.2 j₀) ha.1.le
    have t₁ := mul_le_mul_of_nonneg_left (g.2.2.2 j₁) (sub_nonneg.mpr ha.2.le)
    change _ * (baseline B p q - colPay B p j₀) ≤ _ at t₀
    change _ * (baseline B p q - colPay B p j₁) ≤ _ at t₁
    nlinarith [mul_le_mul_of_nonneg_right mass (show 0≤2*h by positivity)]
  have t₁ := g.2.2.1 r
  have t₂ := g.2.2.1 s
  change rowPay B q r - baseline B p q ≤ _ at t₁
  change rowPay B q s - baseline B p q ≤ _ at t₂
  rw [rm] at t₁
  rw [sm] at t₂
  rcases le_total 0 (q j₀-a) with hy|hy
  · rw [abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hy]; linarith

private theorem report_has_nonatom (P : Rule n m) (E : CellLaws A c) (j : Fin m) :
    ∃ a ∈ Ioo (0:ℝ) 1, law E (stoppedWith P fun x => x.2 j=a) = 0 := by
  classical
  let U (a:ℝ) := stoppedWith P fun x => x.2 j=a
  have hm a : MeasurableSet (U a) := measurable_stoppedWith P
    (measurableSet_eq_fun (measurable_snd.eval (a:=j)) measurable_const)
  have dis : Pairwise (Disjoint on U) := by
    intro a b ab
    apply Set.disjoint_left.mpr
    rintro ω ⟨t,ht,hx⟩ ⟨s,hs,hy⟩
    rcases lt_trichotomy t s with h|h|h
    · exact hs.2 ⟨t,h⟩ ht.1
    · subst s; exact ab (hx.symm.trans hy)
    · exact ht.2 ⟨s,h⟩ hs.1
  have ct := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=law E) hm dis
  by_contra! no
  have sub : Ioo (0:ℝ) 1 ⊆ {a | 0 < law E (U a)} := fun a ha => pos_iff_ne_zero.mpr (no a ha)
  have hz := measure_mono (μ:=volume) sub
  rw [ct.measure_zero volume,Real.volume_Ioo] at hz
  norm_num at hz

/-- Every cell group containing two complete rows is hit at least once with
probability at least one minus the error budget, on each target observation law. -/
theorem paired_row_hit [Nontrivial (Fin m)] {P : Rule n m} {ε δ : ℝ}
    (hc : globallyCorrect P c ε δ) (E : CellLaws A c) {d : ℕ}
    (key : Cell n m → Fin d) (i : Fin d) {r s : Fin n} (hrs : r≠s)
    (hr : ∀ j, key (r,j)=i) (hs : ∀ j, key (s,j)=i) :
    1-ENNReal.ofReal δ ≤ law E (hits P key i) := by
  classical
  obtain ⟨j₀,j₁,hn⟩ := exists_pair_ne (Fin m)
  obtain ⟨a,ha,hzero⟩ := report_has_nonatom P E j₀
  let R := ∑ b : Cell n m, |A b.1 b.2|
  let e := ε+2*R
  let B (h:ℕ) (k : Fin n) (l : Fin m) := A k l + pairBoard r s j₀ a h k l
  have hag h (b:Cell n m) (hb : key b≠i) : A b.1 b.2 = B h b.1 b.2 := by
    obtain ⟨k,l⟩ := b
    have k₁ : k≠r := by rintro rfl; exact hb (hr l)
    have k₂ : k≠s := by rintro rfl; exact hb (hs l)
    simp [B,pairBoard,k₁,k₂]
  let G := stoppedWith P fun x => x.2 j₀≠a
  have all : ∀ᵐ ω ∂law E, ω∈G := by
    have hnul : ∀ᵐ ω ∂law E, ω∉stoppedWith P (fun x => x.2 j₀=a) := by
      simpa [ae_iff] using hzero
    filter_upwards [(hc A E).1,hnul] with ω halt no
    let t := Nat.find halt
    have first : firstStop P t ω := ⟨Nat.find_spec halt,fun k => Nat.find_min halt k.isLt⟩
    exact ⟨t,first,fun h => no ⟨t,first,h⟩⟩
  have hd : law E G = 1 := (measure_congr (ae_eq_univ.mpr all)).trans measure_univ
  have hevent (ω) (hω : ω∈G) : ∀ᶠ h : ℕ in atTop, ω∈error P (B h) ε := by
    obtain ⟨t,first,diff⟩ := hω
    let x := P.advice t (atStage P ω t)
    have pos : 0 < |x.2 j₀-a| := abs_pos.mpr (sub_ne_zero.mpr diff)
    obtain ⟨N,hN⟩ := exists_nat_gt (2*e/|x.2 j₀-a|)
    filter_upwards [eventually_ge_atTop N] with h hh
    refine ⟨t,first,fun good => ?_⟩
    have close k l : |pairBoard r s j₀ a h k l - B h k l| ≤ R := by
      rw [show pairBoard r s j₀ a h k l - B h k l = -A k l by dsimp [B]; ring, abs_neg]
      exact Finset.single_le_sum (fun (b:Cell n m) _ => abs_nonneg (A b.1 b.2)) (Finset.mem_univ (k,l))
    have g : Good (pairBoard r s j₀ a h) e x.1 x.2 := good_under_entrywise_error good close
    have forced := pairBoard_forces hrs hn.symm ha (Nat.cast_nonneg h) g
    exact (not_lt_of_ge forced) ((div_lt_iff₀ pos).mp (hN.trans_le (Nat.cast_le.mpr hh)))
  have prob := measure_eventually_bounded (law E) G (fun h => error P (B h) ε)
    (ENNReal.ofReal δ + law E (hits P key i)) hevent (fun h => grouped_alternative_error_bound hc E key i (B h) (hag h))
  rw [hd, add_comm] at prob
  exact tsub_le_iff_right.mpr prob

/-- Disjoint consecutive row pairs charge distinct sampled groups on the original
target law. An unpaired last row contributes no requirement. -/
theorem expected_ge_paired_rows [Nontrivial (Fin m)] {P : Rule n m} {ε δ : ℝ}
    (hc : globallyCorrect P c ε δ) (E : CellLaws A c) :
    (n/2 : ℕ)*(1-ENNReal.ofReal δ) ≤ expected P E := by
  classical
  let key (b:Cell n m) : Fin (n/2+1) := ⟨b.1.val/2,by have := b.1.isLt; omega⟩
  have hit (i : Fin (n/2)) : 1-ENNReal.ofReal δ ≤ law E (hits P key i.castSucc) := by
    let r : Fin n := ⟨2*i.val,by have := i.isLt; omega⟩
    let s : Fin n := ⟨2*i.val+1,by have := i.isLt; omega⟩
    apply paired_row_hit hc E key i.castSucc (r:=r) (s:=s)
    · intro eq; have := congrArg Fin.val eq; dsimp [r,s] at this; omega
    · intro j; apply Fin.ext; dsimp [key,r]; omega
    · intro j; apply Fin.ext; dsimp [key,s]; omega
  calc
    _ = ∑ _i : Fin (n/2), (1-ENNReal.ofReal δ) := by simp
    _ ≤ ∑ i : Fin (n/2), law E (hits P key i.castSucc) := Finset.sum_le_sum fun i _ => hit i
    _ ≤ ∑ i : Fin (n/2+1), law E (hits P key i) := by
      rw [Fin.sum_univ_castSucc]; exact le_self_add
    _ ≤ _ := sum_hit_probabilities_le_expected P key E

/-- At every confidence level the operational pointwise complexity pays for a
disjoint collection of pairs on the larger side of the matrix. -/
theorem pointwise_ge_paired_action_coverage [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) :
    max (↑(n/2 : ℕ) : ℝ≥0∞) ↑(m/2 : ℕ) * (1-ENNReal.ofReal δ) ≤ pointwise A c ε δ := by
  have row {u v : ℕ} [Nontrivial (Fin v)] (D : Fin u→Fin v→ℝ) :
      (u/2 : ℕ)*(1-ENNReal.ofReal δ) ≤ pointwise D c ε δ := by
    apply le_iInf; intro P
    exact (expected_ge_paired_rows P.2 (noiseless D c)).trans (le_iSup _ (noiseless D c))
  rcases le_total (↑(n/2 : ℕ) : ℝ≥0∞) ↑(m/2 : ℕ) with h|h
  · rw [max_eq_right h,←pointwise_dual A]; exact row (dual A)
  · rw [max_eq_left h]; exact row A

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

