import MatrixGames.GaussianAuxiliaryMargin
import Mathlib.Probability.StrongLaw

/-! Sublinear deletion from a square-integrable sample. The almost-sure
event is common to all masks, even masks chosen using the whole sample. -/
open ProbabilityTheory MeasureTheory Real Filter Finset
open scoped BigOperators Topology NNReal
namespace GameUniqueness.GaussianBridge
open Residual

/-- The empirical mass of every sublinear subset tends to zero under only
integrability of the iid nonnegative masses.  Apply to squared negative
Gaussian parts to delete the heavy coordinates in the comparison. -/
theorem all_sublinear_masks {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hpos : ∀ i ω, 0 ≤ X i ω)
    (hI : Integrable (X 0) P) (hi : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ S : ℕ → Finset ℕ, (∀ n, S n ⊆ range n) →
      Tendsto (fun n => ((S n).card : ℝ) / n) atTop (𝓝 0) →
      Tendsto (fun n => (∑ j ∈ S n, X j ω) / n) atTop (𝓝 0) := by
  let e := fun (k : ℕ) (x : ℝ) => max (x-k) 0
  have em (k : ℕ) : Measurable (e k) := (measurable_id.sub measurable_const).max measurable_const
  have eb (k : ℕ) (ω : Ω) : e k (X 0 ω) ≤ X 0 ω :=
    max_le (sub_le_self _ (Nat.cast_nonneg _)) (hpos 0 ω)
  have ei (k : ℕ) : Integrable (e k ∘ X 0) P :=
    hI.mono' ((em k).comp_aemeasurable hI.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (le_max_right _ _)]
        exact eb k ω)
  have el : Tendsto (fun k => ∫ ω, e k (X 0 ω) ∂P) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun k ω => e k (X 0 ω)) (f := fun _ => (0:ℝ)) (X 0)
      (fun k => (ei k).aestronglyMeasurable) hI
      (fun k => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]; exact eb k ω)
      (ae_of_all _ fun ω => by
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (X 0 ω)]
          with k hk
        exact (max_eq_right (sub_nonpos.mpr hk)).symm)
    simpa only [integral_zero] using H
  have allk : ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto
      (fun n : ℕ => (∑ i ∈ range n, e k (X i ω))/n) atTop (𝓝 (∫ w, e k (X 0 w) ∂P)) := by
    rw [ae_all_iff]
    intro k
    exact strong_law_ae_real (fun i => e k ∘ X i) (ei k)
      (fun i j hij => (hi hij).comp (em k) (em k)) (fun i => (hd i).comp (em k))
  filter_upwards [allk] with ω hω
  intro S hs hsmall
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := (el.eventually_lt_const (half_pos hε)).exists
  have hL : Tendsto (fun n : ℕ => (K:ℝ) * ((S n).card/n : ℝ) +
      (∑ j ∈ range n, e K (X j ω))/n) atTop (𝓝 (∫ w, e K (X 0 w) ∂P)) := by
    simpa only [mul_zero,zero_add] using (hsmall.const_mul (K:ℝ)).add (hω K)
  filter_upwards [hL.eventually_lt_const (hK.trans (half_lt_self hε))] with n hn
  have h1 : (∑ j ∈ S n, X j ω) ≤ (S n).card * (K:ℝ) + ∑ j ∈ range n, e K (X j ω) := by
    calc
      _ ≤ ∑ j ∈ S n, ((K:ℝ) + e K (X j ω)) := Finset.sum_le_sum fun j _ => by
        dsimp [e]; linarith only [le_max_left (X j ω - (K:ℝ)) 0]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul]
        exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg (hs n)
          (fun _ _ _ => le_max_right _ _)) _
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg
    (Finset.sum_nonneg fun i _ => hpos i ω) (Nat.cast_nonneg n))]
  exact h2.trans_lt (by rw [add_div,mul_comm ((S n).card:ℝ),mul_div_assoc]; exact hn)

/-- If a vector and its retained part both have nonzero norm, the squared
distance of their normalizations is at most twice the fraction of the
original energy deleted. -/
theorem normalized_mask {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℝ) (S : Finset J)
    (hv : 0 < length₂ v) (hkeep : 0 < length₂ (fun j => if j ∈ S then 0 else v j)) :
    let w := fun j => if j ∈ S then 0 else v j
    energy (fun j => v j/length₂ v - w j/length₂ w) ≤
      2*(∑ j ∈ S, (v j)^2)/energy v := by
  let w := fun j => if j ∈ S then 0 else v j
  let a := length₂ v
  let b := length₂ w
  have ha : a^2 = energy v := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb : b^2 = energy w := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hz : energy w + ∑ j ∈ S, (v j)^2 = energy v := by
    have eqS : ∑ j ∈ S, (v j)^2 = ∑ j, if j ∈ S then (v j)^2 else 0 := by
      simp only [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [eqS,energy,←Finset.sum_add_distrib,energy]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [w,hj]
  have hab : b ≤ a := by
    have hsum := Finset.sum_nonneg (s := S) (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _)
    nlinarith [show 0 ≤ a from hv.le]
  have hd : dot v w = energy w := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [w,hj,sq]
  have he : energy (fun j => v j/a-w j/b) = energy v/a^2 + energy w/b^2-2*dot v w/(a*b) := by
    simp only [energy,dot,←Finset.sum_div,Finset.mul_sum,
      Finset.sum_div,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  change energy (fun j => v j/a-w j/b) ≤ _
  have ha' : a ≠ 0 := hv.ne'
  have hb' : b ≠ 0 := hkeep.ne'
  have he' : energy (fun j => v j/a-w j/b) = 2-2*b/a := by
    rw [he,hd,←ha,←hb]
    field_simp
    ring
  rw [he',←ha]
  apply (le_div_iff₀ (sq_pos_of_pos hv)).2
  rw [show (2-2*b/a)*a^2 = 2*a^2-2*b*a by field_simp; ring]
  nlinarith only [hz,ha,hb,mul_nonneg (show 0 ≤ b from hkeep.le) (sub_nonneg.mpr hab)]

/-- The normalized empirical direction converges against every fixed
Lipschitz test, almost surely and simultaneously for every sublinear mask.
The unmasked coordinates may have any nonnegative square-integrable law. -/
theorem masked_direction_test {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hnn : ∀ i ω, 0 ≤ X i ω)
    (hI₂ : Integrable (fun ω => (X 0 ω)^2) P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hpos : 0 < ∫ ω, (X 0 ω)^2 ∂P) {L : ℝ≥0} (f : ℝ → ℝ) (hf : LipschitzWith L f) :
    let a := sqrt (∫ ω, (X 0 ω)^2 ∂P)
    ∀ᵐ ω ∂P, ∀ S : ℕ → Finset ℕ, (∀ n, S n ⊆ range n) →
      Tendsto (fun n => ((S n).card : ℝ) / n) atTop (𝓝 0) →
      let A := fun n => sqrt ((∑ j ∈ range n, (X j ω)^2 - ∑ j ∈ S n, (X j ω)^2) / n)
      Tendsto (fun n => (∑ j ∈ range n, f ((if j ∈ S n then 0 else X j ω)/A n))/n)
        atTop (𝓝 (∫ w, f (X 0 w/a) ∂P)) := by
  intro a
  have ha : 0 < a := sqrt_pos.mpr hpos
  have hi₁ := ((memLp_two_iff_integrable_sq (hd 0).aemeasurable_fst.aestronglyMeasurable).mpr
    hI₂).integrable (by norm_num)
  let g := fun x : ℝ => f (x/a)
  have gm : Measurable g := hf.continuous.measurable.comp (measurable_id.div_const _)
  have gi : Integrable (g ∘ X 0) P := by
    apply ((hi₁.abs.const_mul ((L:ℝ)/a)).add (integrable_const |f 0|)).mono'
      (gm.comp_aemeasurable (hd 0).aemeasurable_fst).aestronglyMeasurable
    apply ae_of_all
    intro ω
    have h := hf.dist_le_mul (X 0 ω/a) 0
    simp only [Real.dist_eq,sub_zero,abs_div,abs_of_pos ha] at h
    change |f (X 0 ω/a)| ≤ _
    calc
      _ = |(f (X 0 ω/a)-f 0) + f 0| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add_right h _)
      _ = _ := by dsimp; ring
  have sqM : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have si : Pairwise fun i j => IndepFun (fun ω => (X i ω)^2) (fun ω => (X j ω)^2) P :=
    fun _ _ hij => (hi hij).comp sqM sqM
  have sd : ∀ i, IdentDistrib (fun ω => (X i ω)^2) (fun ω => (X 0 ω)^2) P P :=
    fun i => (hd i).comp sqM
  have mask₂ := all_sublinear_masks P (fun i ω => (X i ω)^2) (fun _ _ => sq_nonneg _) hI₂ si sd
  have mask₁ := all_sublinear_masks P X hnn hi₁ hi hd
  have law₂ := strong_law_ae_real _ hI₂ si sd
  have law₁ := strong_law_ae_real X hi₁ hi hd
  have lawg := strong_law_ae_real (fun i => g ∘ X i) gi
    (fun _ _ hij => (hi hij).comp gm gm) (fun i => (hd i).comp gm)
  filter_upwards [mask₁,mask₂,law₁,law₂,lawg] with ω m₁ m₂ l₁ l₂ lg
  intro S hS hs A
  have limA : Tendsto A atTop (𝓝 a) := by
    simpa only [A,a,sub_div,sub_zero] using (l₂.sub (m₂ S hS hs)).sqrt
  have li := limA.inv₀ ha.ne'
  have ha0 : Tendsto (fun n => |(A n)⁻¹-a⁻¹|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (li.sub_const a⁻¹).abs
  let E := fun n : ℕ => (L:ℝ)*|(A n)⁻¹-a⁻¹| *((∑ j ∈ range n, X j ω)/n) +
    (L:ℝ)*a⁻¹*((∑ j ∈ S n, X j ω)/n)
  have le0 : Tendsto E atTop (𝓝 0) := by
    simpa only [E,mul_zero,zero_mul,add_zero] using
      ((ha0.const_mul (L:ℝ)).mul l₁).add ((m₁ S hS hs).const_mul ((L:ℝ)*a⁻¹))
  apply Filter.Tendsto.congr' (f₁ := fun n : ℕ =>
    ((∑ j ∈ range n, f ((if j ∈ S n then 0 else X j ω)/A n))/n -
      (∑ j ∈ range n, g (X j ω))/n) + (∑ j ∈ range n, g (X j ω))/n)
    (Eventually.of_forall fun _ => sub_add_cancel ..)
  rw [←zero_add (∫ w, f (X 0 w/a) ∂P)]
  apply (Filter.Tendsto.add _ lg)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ le0
    intro n
    rw [←sub_div,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n),←sum_sub_distrib]
    apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg n)).trans
    have local_bound (j : ℕ) : |f ((if j ∈ S n then 0 else X j ω)/A n)-g (X j ω)| ≤
        (L:ℝ)*|(A n)⁻¹-a⁻¹| *X j ω + (if j ∈ S n then (L:ℝ)*a⁻¹*X j ω else 0) := by
      have h := hf.dist_le_mul ((if j ∈ S n then 0 else X j ω)/A n) (X j ω/a)
      simp only [Real.dist_eq] at h
      apply h.trans
      by_cases hj : j ∈ S n
      · simp only [hj,if_true,zero_div,zero_sub,abs_neg,abs_div,abs_of_nonneg (hnn j ω),
          abs_of_pos ha,div_eq_mul_inv,zero_mul,abs_mul,abs_of_pos (inv_pos.mpr ha)]
        have nn : 0 ≤ (L:ℝ)*|(A n)⁻¹-a⁻¹| *X j ω :=
          mul_nonneg (mul_nonneg L.coe_nonneg (abs_nonneg _)) (hnn j ω)
        linarith only [nn,show (L:ℝ)*(X j ω*a⁻¹) = L*a⁻¹*X j ω by ring]
      · simp only [hj,if_false,add_zero,div_eq_mul_inv,←mul_sub,abs_mul,abs_of_nonneg (hnn j ω)]
        exact le_of_eq (by ring)
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => local_bound j)
      (Nat.cast_nonneg n)).trans
    have hsum : ∑ j ∈ range n, (if j ∈ S n then (L:ℝ)*a⁻¹*X j ω else 0) =
        ∑ j ∈ S n, (L:ℝ)*a⁻¹*X j ω := by
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hS n)]
    simp only [Finset.sum_add_distrib,hsum,←Finset.mul_sum,add_div,E,mul_div_assoc,le_refl]

end GameUniqueness.GaussianBridge
