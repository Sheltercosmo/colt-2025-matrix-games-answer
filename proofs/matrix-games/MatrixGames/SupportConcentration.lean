import MatrixGames.SupportDeletionLikelihood
import MatrixGames.SupportSizeFromDeletionScores
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Variance

/-! Finite-dimensional concentration of the actual support of a symmetric iid game. -/
namespace GameUniqueness.SupportConcentration
open MeasureTheory Set ActualDeletion ActualSupport MedianSupport Selector
open scoped BigOperators NNReal

noncomputable def passG {n m : ℕ} (μ : Measure ℝ) (z : Flat n m) : ℝ≥0 :=
  G (Measure.pi fun _ : Fin n => μ) (readBoard z)

private theorem hmQ (n m : ℕ) : Measurable (@Q n m) := by
  have hm : Measurable (readBoard (R := Fin n) (C := Fin m)) := by unfold readBoard; fun_prop
  exact measurable_const.sub (((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
    (measurable_K.comp hm)).div_const _)

/-- The fresh-column passing probability tracks the unused column fraction. -/
theorem iid_G_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (h : ℝ) (hh : 0 < h) (h1 : h ≤ 1) :
    (law μ n m).real {z : Flat n m | h ≤ |(1-(K (readBoard z):ℝ)/m) - (passG μ z:ℝ)|} ≤
      2*Real.exp (1/4-(m:ℝ)*h^2/16) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let τ := fun (z : Flat n m) (ij : Fin m × Fin n) => -z (ij.2,ij.1)
  have ht : MeasurePreserving τ (law μ n m) (law μ m n) :=
    (BandLaw.preserve_coordinates μ (fun (_ : Fin m × Fin n) a => -a) (fun _ => sym)).comp
      (TieRates.iid_restrict μ (Equiv.prodComm (Fin m) (Fin n)).toEmbedding)
  let E := {z : Flat m n | h ≤ |Q z-(passF μ z:ℝ)|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((hmQ m n).sub (measurable_passF μ).coe_nnreal_real))
  have eq : {z : Flat n m | h ≤ |(1-(K (readBoard z):ℝ)/m) - (passG μ z:ℝ)|}
      =ᵐ[law μ n m] τ ⁻¹' E := by
    filter_upwards [iid_atomless_unique_equal_support (R := Fin n) (C := Fin m) μ] with z hz
    obtain ⟨he,hk⟩ := reflected_scores μ sym (readBoard z) hz
    let A := readBoard z
    change (h ≤ |(1-(K A:ℝ)/m) - (G _ A:ℝ)|) = (h ≤ |(1-(K (dual A):ℝ)/m) - (F _ (dual A):ℝ)|)
    rw [he,hk]
  rw [measureReal_congr eq]
  change ((law μ n m) (τ ⁻¹' E)).toReal ≤ _
  rw [ht.measure_preimage hE.nullMeasurableSet]
  exact iid_F_concentration μ m n hm hn h hh h1

/-- Both tails of the actual mixed-strategy support fraction, with constants
independent of the symmetric atomless entry law and no moment assumption. -/
theorem iid_support_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) (hn : 0 < n)
    (h : ℝ) (hh : 0 < h) (h1 : h ≤ 1) :
    (law μ n n).real {z : Flat n n | h ≤ |(K (readBoard z):ℝ)/n-1/2|} ≤
      4*Real.exp (1/4-(n:ℝ)*h^2/16) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have b := support_deviation_le (law μ n n) Q (fun z => (passF μ z:ℝ))
    (fun z => (passG μ z:ℝ)) h (fun z => scores_bracket μ sym (readBoard z))
  have he : {z : Flat n n | h ≤ |(K (readBoard z):ℝ)/n-1/2|} = {z | h ≤ |Q z-1/2|} := by
    ext z
    simp only [Set.mem_setOf_eq,Q]
    rw [show (1-(K (readBoard z):ℝ)/n)-1/2 = -((K (readBoard z):ℝ)/n-1/2) by ring,abs_neg]
  rw [he]
  apply b.trans
  exact (add_le_add (iid_F_concentration μ n n hn hn h hh h1)
    (iid_G_concentration μ sym n n hn hn h hh h1)).trans_eq (by ring)

/-- Integrating the tail gives both a second moment about the deterministic
center n/2 and a variance bound linear in the dimension. -/
theorem iid_support_variance (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) (hn : 0 < n) :
    (∫ z : Flat n n, ((K (readBoard z):ℝ)-(n:ℝ)/2)^2 ∂law μ n n) ≤
      64 * Real.exp (1/4) * n ∧
    ProbabilityTheory.variance (fun z : Flat n n => (K (readBoard z):ℝ)) (law μ n n) ≤
      64 * Real.exp (1/4) * n := by
  let ν := law μ n n
  let x := fun z : Flat n n => (K (readBoard z):ℝ)
  let d := fun z => x z/n-1/2
  let X := fun z => ((n:ℝ)/16)*(d z)^2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : Measurable x := by
    have hb : Measurable (readBoard (R := Fin n) (C := Fin n)) := by unfold readBoard; fun_prop
    exact (Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp (measurable_K.comp hb)
  have hd : Measurable d := (hm.div_const n).sub_const _
  have hxb (z) : x z ≤ n := by
    dsimp [x]
    exact_mod_cast (show K (readBoard z) ≤ n by simpa [K] using Finset.card_le_univ (support (p (readBoard z))))
  have hdb (z) : |d z| ≤ 1 := by
    have h1 := (div_le_one hn').mpr (hxb z)
    have h0 : 0 ≤ x z / n := by dsimp [x]; positivity
    dsimp only [d]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hLp : MemLp d 2 ν := MemLp.of_bound hd.aestronglyMeasurable 1
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hdb z)
  have hXi : Integrable X ν := hLp.integrable_sq.const_mul _
  have tail (t : ℝ) (ht : 0 < t) :
      ν.real {z | t < X z} ≤ (4*Real.exp (1/4)) * Real.exp (-t) := by
    let h := Real.sqrt (16*t/n)
    have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
    have hs : h^2 = 16*t/n := Real.sq_sqrt (by positivity)
    have sub : {z | t < X z} ⊆ {z | h ≤ |d z|} := by
      intro z hz
      change t < ((n:ℝ)/16)*(d z)^2 at hz
      change h ≤ |d z|
      rw [← Real.sqrt_sq_eq_abs (d z)]
      apply Real.sqrt_le_sqrt
      apply (div_le_iff₀ hn').mpr
      exact (mul_le_mul_of_nonneg_left hz.le (by norm_num : 0 ≤ (16:ℝ))).trans_eq (by ring)
    by_cases h1 : h ≤ 1
    · apply (measureReal_mono sub).trans
      have hc := iid_support_concentration μ sym n hn h hh h1
      have he : (n:ℝ)*h^2/16 = t := by rw [hs]; field_simp
      exact hc.trans_eq (by rw [he,Real.exp_sub,Real.exp_neg]; ring)
    · have ze : {z | t < X z} = ∅ := Set.Subset.antisymm (fun z hz =>
        (h1 ((sub hz).trans (hdb z))).elim) (Set.empty_subset _)
      rw [ze,measureReal_empty]
      positivity
  have hEX : (∫ z, X z ∂ν) ≤ 4*Real.exp (1/4) := by
    rw [hXi.integral_eq_integral_meas_lt (.of_forall fun z => mul_nonneg
      (div_nonneg hn'.le (by norm_num)) (sq_nonneg (d z)))]
    calc
      _ ≤ ∫ t in Ioi (0:ℝ), (4*Real.exp (1/4))*Real.exp (-t) := by
        apply integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg)
          ((integrableOn_exp_neg_Ioi 0).const_mul _)
        filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
        exact tail t ht
      _ = _ := by rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  let c : ℝ := n/2
  have link (z) : (x z-c)^2 = (16*(n:ℝ))*X z := by dsimp [c,X,d]; field_simp; ring
  have bound : (∫ z, (x z-c)^2 ∂ν) ≤ 64 * Real.exp (1/4) * n := by
    simp_rw [link,integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hEX (by positivity)).trans_eq
    ring
  refine ⟨bound,?_⟩
  have hxl : MemLp x 2 ν := MemLp.of_bound hm.aestronglyMeasurable n
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ x z by dsimp [x]; positivity)]; exact hxb z)
  have hyl : MemLp (fun z => x z-c) 2 ν := hxl.sub (memLp_const c)
  have shift : ProbabilityTheory.variance x ν = ProbabilityTheory.variance (fun z => x z-c) ν := by
    rw [ProbabilityTheory.variance_eq_integral hm.aemeasurable,
      ProbabilityTheory.variance_eq_integral (hm.sub_const _).aemeasurable,
      integral_sub (hxl.integrable one_le_two) (integrable_const c)]
    simp only [integral_const,measureReal_univ_eq_one,one_smul]
    congr 1
    ext z
    ring
  change ProbabilityTheory.variance x ν ≤ _
  rw [shift]
  exact (ProbabilityTheory.variance_le_expectation_sq hyl.aestronglyMeasurable).trans bound

end GameUniqueness.SupportConcentration
