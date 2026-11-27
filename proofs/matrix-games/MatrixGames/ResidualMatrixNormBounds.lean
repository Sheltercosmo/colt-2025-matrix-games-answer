import MatrixGames.FiniteRademacherContraction
import MatrixGames.BoundedDifferences
import Mathlib.Probability.Variance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Second-moment end of the symmetrization estimate for the residual matrix.
The Rademacher expectation is computed by exact averaging over the two
possible signs at each row. -/
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
namespace GameUniqueness.Residual

variable {J : Type*} [Fintype J]

def energy (v : J → ℝ) : ℝ := ∑ j, (v j)^2
noncomputable def length₂ (v : J → ℝ) := sqrt (energy v)

noncomputable def signMean {E : Type*} [AddCommGroup E] (f : E → ℝ) :
    List E → E → ℝ
  | [], z => f z
  | x :: xs, z => (signMean f xs (z+x) + signMean f xs (z-x))/2

private theorem energy_nonneg (z : J → ℝ) : 0 ≤ energy z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem parallelogram (x y : J → ℝ) :
    energy (x+y) + energy (x-y) = 2*(energy x+energy y) := by
  simp only [energy, ←Finset.sum_add_distrib,Finset.mul_sum,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sign_second_moment (xs : List (J → ℝ)) (z : J → ℝ) :
    signMean energy xs z = energy z + (xs.map energy).sum := by
  induction xs generalizing z with
  | nil => simp [signMean]
  | cons x xs ih =>
    simp only [signMean,ih,List.map_cons,List.sum_cons]
    linarith only [parallelogram z x]

private theorem mean_sq_le {E : Type*} [AddCommGroup E] (f : E → ℝ) (xs : List E) (z : E) :
    (signMean f xs z)^2 ≤ signMean (fun v => (f v)^2) xs z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [signMean]
    nlinarith only [ih (z+x), ih (z-x),sq_nonneg (signMean f xs (z+x) - signMean f xs (z-x))]

theorem signed_mean_le (xs : List (J → ℝ)) (z : J → ℝ) :
    signMean length₂ xs z ≤ sqrt (energy z + (xs.map energy).sum) := by
  have h := mean_sq_le (@length₂ J _) xs z
  simp only [length₂,Real.sq_sqrt (energy_nonneg _),sign_second_moment] at h
  exact Real.le_sqrt_of_sq_le h

theorem signed_rows_le {n : ℕ} (A : Fin n → J → ℝ) :
    signMean length₂ (List.ofFn A) 0 ≤ sqrt (∑ i, ∑ j, (A i j)^2) := by
  simpa [energy, List.map_ofFn, Fin.sum_ofFn, Function.comp_def] using signed_mean_le (List.ofFn A) 0

private theorem measurable_signMean {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (A : Fin n → Ω → J → ℝ) (hm : ∀ i j, Measurable fun ω => A i ω j)
    (z : Ω → J → ℝ) (hz : ∀ j, Measurable fun ω => z ω j) :
    Measurable fun ω => signMean length₂ (List.ofFn fun i => A i ω) (z ω) := by
  induction n generalizing z with
  | zero =>
    simp only [List.ofFn_zero,signMean,length₂,energy]
    fun_prop
  | succ n ih =>
    simp only [List.ofFn_succ,signMean]
    apply Measurable.div_const
    apply Measurable.add
    · exact ih (fun i => A i.succ) (fun i => hm i.succ) (fun ω => z ω+A 0 ω)
        (fun j => (hz j).add (hm 0 j))
    · exact ih (fun i => A i.succ) (fun i => hm i.succ) (fun ω => z ω-A 0 ω)
        (fun j => (hz j).sub (hm 0 j))

private theorem nonneg_signMean {E : Type*} [AddCommGroup E] (f : E → ℝ) (hf : ∀ z, 0 ≤ f z)
    (xs : List E) (z : E) : 0 ≤ signMean f xs z := by
  induction xs generalizing z with
  | nil => exact hf z
  | cons x xs ih => exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

/-- After symmetrization the linear Rademacher term costs exactly the square
root of the Frobenius second moment. Only individual cell second moments are
needed; dependence among entries is permitted for this step. -/
theorem random_signed_rows_integrable_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (A : Ω → Fin n → J → ℝ) (τ : ℝ) (ht : 0 ≤ τ)
    (hm : ∀ i j, Measurable fun ω => A ω i j)
    (hL : ∀ i j, MemLp (fun ω => A ω i j) 2 μ)
    (hV : ∀ i j, ∫ ω, (A ω i j)^2 ∂μ ≤ τ^2) :
    Integrable (fun ω => signMean length₂ (List.ofFn (A ω)) 0) μ ∧
    (∫ ω, signMean length₂ (List.ofFn (A ω)) 0 ∂μ) ≤
      sqrt ((n:ℝ) * Fintype.card J) * τ := by
  let f := fun ω => signMean length₂ (List.ofFn (A ω)) 0
  let s := fun ω => ∑ i, ∑ j, (A ω i j)^2
  have hS : Integrable s μ := integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => (hL i j).integrable_sq
  have hs (ω) : 0 ≤ s ω := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsm : Measurable s := by dsimp [s]; fun_prop
  have hs₂ : MemLp (fun ω => sqrt (s ω)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hsm.sqrt.aestronglyMeasurable).mpr
    simpa only [Real.sq_sqrt (hs _)] using hS
  have hf0 (ω) : 0 ≤ f ω := nonneg_signMean length₂ (fun z => sqrt_nonneg _) _ _
  have hfM : Measurable f := measurable_signMean (fun i ω => A ω i) hm _ (fun _ => measurable_const)
  have hf : Integrable f μ := (hs₂.integrable (by norm_num)).mono' hfM.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)] using signed_rows_le (A ω))
  refine ⟨hf, ?_⟩
  have HE : ∫ ω, s ω ∂μ ≤ (n:ℝ) * Fintype.card J * τ^2 := by
    dsimp [s]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hL i j).integrable_sq))]
    simp_rw [integral_finset_sum _ (fun j _ => (hL _ j).integrable_sq)]
    calc _ ≤ ∑ _i : Fin n, ∑ _j : J, τ^2 := Finset.sum_le_sum fun i _ =>
           Finset.sum_le_sum fun j _ => hV i j
         _ = _ := by simp [mul_assoc]
  have hv := variance_nonneg (fun ω => sqrt (s ω)) μ
  rw [variance_def' hs₂] at hv
  change 0 ≤ (∫ ω, (sqrt (s ω))^2 ∂μ) - (∫ ω, sqrt (s ω) ∂μ)^2 at hv
  simp_rw [Real.sq_sqrt (hs _)] at hv
  have H : (∫ ω, sqrt (s ω) ∂μ)^2 ≤ (sqrt ((n:ℝ)*Fintype.card J)*τ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  apply (integral_mono hf (hs₂.integrable (by norm_num)) (fun ω => signed_rows_le (A ω))).trans
  exact (sq_le_sq₀ (integral_nonneg fun _ => sqrt_nonneg _) (by positivity)).mp H

theorem random_signed_rows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (A : Ω → Fin n → J → ℝ) (τ : ℝ) (ht : 0 ≤ τ)
    (hm : ∀ i j, Measurable fun ω => A ω i j)
    (hL : ∀ i j, MemLp (fun ω => A ω i j) 2 μ)
    (hV : ∀ i j, ∫ ω, (A ω i j)^2 ∂μ ≤ τ^2) :
    (∫ ω, signMean length₂ (List.ofFn (A ω)) 0 ∂μ) ≤
      sqrt ((n:ℝ) * Fintype.card J) * τ :=
  (random_signed_rows_integrable_bound μ A τ ht hm hL hV).2

open GameUniqueness.Contraction

private theorem mean_times_signCount {T : Type*} [Fintype T] [Nonempty T]
    (vs : List (T → ℝ)) (a : T → ℝ) :
    (2:ℝ)^vs.length * signMean peak vs a = signSum a vs := by
  induction vs generalizing a with
  | nil => simp [signMean,signSum]
  | cons x xs ih =>
    simp only [List.length_cons,pow_succ,signMean,signSum,←ih]
    ring

def dot (x y : J → ℝ) := ∑ j, x j * y j

private theorem dot_le (x y : J → ℝ) (hy : energy y ≤ 1) : dot x y ≤ length₂ x := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  apply Real.le_sqrt_of_sq_le
  exact H.trans ((mul_le_mul_of_nonneg_left hy (energy_nonneg x)).trans_eq (mul_one _))

private theorem absSigns_to_linear {T : Type*} [Fintype T] [Nonempty T]
    (vs : List (T → ℝ)) (a : T → ℝ) :
    signMean peak (vs.map (fun v => abs ∘ v)) a ≤ signMean peak vs a := by
  apply (le_of_mul_le_mul_left (a := (2:ℝ)^vs.length) _ (by positivity))
  have H := absolute_contraction a vs
  rw [← mean_times_signCount, ← mean_times_signCount] at H
  simpa using H

private theorem linearSigns_le {T : Type*} [Fintype T] [Nonempty T]
    (vs : List (J → ℝ)) (test : T → J → ℝ) (hunit : ∀ t, energy (test t) ≤ 1)
    (z : J → ℝ) :
    signMean peak (vs.map (fun row t => dot row (test t))) (fun t => dot z (test t)) ≤
      signMean length₂ vs z := by
  induction vs generalizing z with
  | nil => exact Finset.sup'_le Finset.univ_nonempty _ (fun t _ => dot_le z (test t) (hunit t))
  | cons v vs ih =>
    have plus : (fun t => dot z (test t)) + (fun t => dot v (test t)) =
        fun t => dot (z+v) (test t) := by funext t; simp [dot,add_mul,Finset.sum_add_distrib]
    have minus : (fun t => dot z (test t)) - (fun t => dot v (test t)) =
        fun t => dot (z-v) (test t) := by funext t; simp [dot,sub_mul,Finset.sum_sub_distrib]
    simp only [List.map_cons, signMean,plus,minus]
    linarith only [ih (z+v), ih (z-v)]

/-- Full finite Rademacher contraction to the Euclidean row norm, on each
fixed sample and for arbitrary deterministic finite families of unit tests. -/
theorem contracted_rows_le {T : Type*} [Fintype T] [Nonempty T]
    (vs : List (J → ℝ)) (test : T → J → ℝ) (hunit : ∀ t, energy (test t) ≤ 1) :
    signMean peak (vs.map (fun row t => |dot row (test t)|)) 0 ≤ signMean length₂ vs 0 := by
  have h := (absSigns_to_linear (vs.map (fun row t => dot row (test t))) 0).trans
    (show signMean peak (vs.map (fun row t => dot row (test t))) 0 ≤ signMean length₂ vs 0 by
      simpa [dot] using linearSigns_le vs test hunit 0)
  simpa [List.map_map,Function.comp_def] using h

/-- Swapping the observation and its independent copy separately in *any*
chosen rows preserves the joint measure. No symmetry of the source law enters. -/
theorem ghost_row_swaps {R I : Type*} [MeasurableSpace R] [Fintype I]
    (ν : Measure R) [IsProbabilityMeasure ν] (s : I → Bool) :
    MeasurePreserving
      (fun p : I → R × R => fun i => if s i then p i else (p i).swap)
      (Measure.pi (fun _ : I => ν.prod ν)) (Measure.pi (fun _ : I => ν.prod ν)) := by
  apply measurePreserving_pi (f := fun i (p : R × R) => if s i then p else p.swap)
    (fun _ : I => ν.prod ν) (fun _ : I => ν.prod ν)
  intro i
  cases h : s i
  · simpa only [h, Bool.false_eq_true, if_false] using (Measure.measurePreserving_swap
      (μ := ν) (ν := ν))
  · simpa only [h, if_true] using (MeasurePreserving.id (ν.prod ν))

/-- Integrated symmetrization identity for every fixed row sign vector. -/
theorem ghost_sign_invariance {R I T : Type*} [MeasurableSpace R] [Fintype I]
    [Fintype T] [Nonempty T] (ν : Measure R) [IsProbabilityMeasure ν]
    (s : I → Bool) (g : T → R → ℝ) (hm : ∀ t, Measurable (g t)) :
    (∫ w : I → R × R, peak (fun t => ∑ i : I, if s i then g t (w i).1 - g t (w i).2
      else -(g t (w i).1 - g t (w i).2)) ∂Measure.pi (fun _ : I => ν.prod ν)) =
    ∫ w : I → R × R, peak (fun t => ∑ i : I, (g t (w i).1 - g t (w i).2))
      ∂Measure.pi (fun _ : I => ν.prod ν) := by
  classical
  let f := fun w : I → R × R => peak (fun t => ∑ i, (g t (w i).1-g t (w i).2))
  have hmf : Measurable f := by
    have h : f = Finset.univ.sup' Finset.univ_nonempty
        (fun (t : T) (w : I → R × R) => ∑ i : I, (g t (w i).1-g t (w i).2)) := by
      funext w
      simp only [f,peak,Finset.sup'_apply]
    rw [h]
    apply Finset.measurable_sup'
    intro t _
    exact Finset.measurable_sum _ (fun i _ =>
      ((hm t).comp (measurable_fst.comp (measurable_pi_apply i))).sub
      ((hm t).comp (measurable_snd.comp (measurable_pi_apply i))))
  have hp := ghost_row_swaps ν s
  have H := integral_map (μ := Measure.pi (fun _ : I => ν.prod ν)) (f := f)
    hp.measurable.aemeasurable hmf.aestronglyMeasurable
  rw [hp.map_eq] at H
  apply Eq.trans _ H.symm
  congr 1
  funext w
  apply congrArg peak
  funext t
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [h,sub_eq_add_neg,add_comm]

private theorem peak_sub_le {T : Type*} [Fintype T] [Nonempty T] (f g : T → ℝ) :
    peak (f-g) ≤ peak f + peak (-g) := by
  apply Finset.sup'_le Finset.univ_nonempty
  intro t _
  simpa [Pi.sub_apply,Pi.neg_apply,sub_eq_add_neg] using add_le_add
    (Finset.le_sup' f (Finset.mem_univ t)) (Finset.le_sup' (-g) (Finset.mem_univ t))

private theorem signedDifference {T : Type*} [Fintype T] [Nonempty T]
    (P : List ((T→ℝ) × (T→ℝ))) (a b : T → ℝ) :
    signMean peak (P.map (fun p => p.1-p.2)) (a-b) ≤
      signMean peak (P.map Prod.fst) a + signMean peak (P.map Prod.snd) (-b) := by
  induction P generalizing a b with
  | nil => exact peak_sub_le a b
  | cons r rs ih =>
    simp only [List.map_cons,signMean]
    have hp := ih (a+r.1) (b+r.2)
    have hm := ih (a-r.1) (b-r.2)
    rw [show a-b+(r.1-r.2)=(a+r.1)-(b+r.2) by abel,
      show a-b-(r.1-r.2)=(a-r.1)-(b-r.2) by abel]
    rw [show -(b+r.2) = -b-r.2 by abel] at hp
    rw [show -(b-r.2) = -b+r.2 by abel] at hm
    linarith only [hp,hm]

/-- Samplewise treatment of both copies in the symmetrized empirical process. -/
theorem ghost_contracted_rows {T : Type*} [Fintype T] [Nonempty T]
    (P : List ((J→ℝ) × (J→ℝ))) (test : T → J → ℝ) (hu : ∀ t, energy (test t) ≤ 1) :
    signMean peak (P.map (fun p t => |dot p.1 (test t)| - |dot p.2 (test t)|)) 0 ≤
      signMean length₂ (P.map Prod.fst) 0 + signMean length₂ (P.map Prod.snd) 0 := by
  let g := fun (x : J → ℝ) t => |dot x (test t)|
  have H := signedDifference (P.map (fun z => (g z.1,g z.2))) 0 0
  simp only [sub_zero,neg_zero,List.map_map,Function.comp_def] at H
  apply H.trans
  apply add_le_add
  · simpa [List.map_map,Function.comp_def,g] using contracted_rows_le (P.map Prod.fst) test hu
  · simpa [List.map_map,Function.comp_def,g] using contracted_rows_le (P.map Prod.snd) test hu

/-- The recursive average is exactly the uniform sum over all sign choices. -/
theorem signMean_explicit {E : Type*} [AddCommGroup E] (f : E → ℝ) {n : ℕ}
    (X : Fin n → E) (a : E) :
    (2:ℝ)^n * signMean f (List.ofFn X) a =
      ∑ s : Fin n → Bool, f (a + ∑ i, (if s i then X i else -X i)) := by
  classical
  induction n generalizing a with
  | zero => simp [signMean]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp]
    simp only [List.ofFn_succ,signMean,pow_succ,e,Fin.consEquiv_apply,
      Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ, Bool.false_eq_true,if_false,if_true]
    rw [show (2:ℝ)^n * 2 * ((
      signMean f (List.ofFn fun i => X i.succ) (a+X 0) +
      signMean f (List.ofFn fun i => X i.succ) (a-X 0))/2) =
      2^n * signMean f (List.ofFn fun i => X i.succ) (a+X 0) +
      2^n * signMean f (List.ofFn fun i => X i.succ) (a-X 0) by ring,ih,ih]
    simp only [sub_eq_add_neg,add_assoc]

theorem iid_coordinate {I R : Type*} [Fintype I] [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] (i : I) :
    MeasurePreserving (fun x : I → R => x i) (Measure.pi fun _ : I => ν) ν := by
  classical
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change (Measure.pi fun _ : I => ν) (Function.eval i ⁻¹' s) = ν s
  rw [← Set.univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Function.update_of_ne hb]
  · simp

private theorem first_copy {R I : Type*} [Fintype I] [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] (i : I) :
    MeasurePreserving (fun w : I → R × R => (w i).1)
      (Measure.pi fun _ : I => ν.prod ν) ν :=
  (show MeasurePreserving Prod.fst (ν.prod ν) ν from ⟨measurable_fst,by simp⟩).comp
    (iid_coordinate (ν.prod ν) i)

private theorem second_copy {R I : Type*} [Fintype I] [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] (i : I) :
    MeasurePreserving (fun w : I → R × R => (w i).2)
      (Measure.pi fun _ : I => ν.prod ν) ν :=
  (show MeasurePreserving Prod.snd (ν.prod ν) ν from ⟨measurable_snd,by simp⟩).comp
    (iid_coordinate (ν.prod ν) i)

/-- Independent row exchangeability implements the entire Rademacher
average inside the integral, including the finite maximum over tests. -/
theorem integrated_ghost_signs {R T : Type*} [MeasurableSpace R]
    {n : ℕ} [Fintype T] [Nonempty T] (ν : Measure R) [IsProbabilityMeasure ν]
    (g : T → R → ℝ) (hm : ∀ t, Measurable (g t)) (hi : ∀ t, Integrable (g t) ν) :
    (∫ w : Fin n → R × R, signMean peak
      (List.ofFn fun i t => g t (w i).1 - g t (w i).2) 0
      ∂Measure.pi (fun _ : Fin n => ν.prod ν)) =
    ∫ w : Fin n → R × R, peak (fun t => ∑ i, (g t (w i).1 - g t (w i).2))
      ∂Measure.pi (fun _ : Fin n => ν.prod ν) := by
  classical
  let μ := Measure.pi (fun _ : Fin n => ν.prod ν)
  let d := fun (w : Fin n → R × R) (i : Fin n) (t : T) => g t (w i).1-g t (w i).2
  let S := fun (s : Fin n → Bool) (w : Fin n → R × R) => peak
    (fun t => ∑ i, (if s i then d w i t else -d w i t))
  have hdm (i : Fin n) (t : T) : Measurable fun w => d w i t :=
    ((hm t).comp (first_copy ν i).measurable).sub ((hm t).comp (second_copy ν i).measurable)
  have hdi (i : Fin n) (t : T) : Integrable (fun w => d w i t) μ :=
    (((first_copy ν i).integrable_comp (hm t).aestronglyMeasurable).2 (hi t)).sub
      (((second_copy ν i).integrable_comp (hm t).aestronglyMeasurable).2 (hi t))
  have hs (s) : Integrable (S s) μ := by
    apply integrable_peak
    · intro t
      apply Finset.measurable_sum
      intro i _
      cases h : s i <;> simp only [h, Bool.false_eq_true, if_true, if_false]
      · exact (hdm i t).neg
      · exact hdm i t
    · intro t
      apply integrable_finset_sum
      intro i _
      cases h : s i <;> simp only [h, Bool.false_eq_true, if_true, if_false]
      · exact (hdi i t).neg
      · exact hdi i t
  have H (w) : (2:ℝ)^n * signMean peak (List.ofFn (d w)) 0 = ∑ s, S s w := by
    rw [signMean_explicit]
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg peak
    funext t
    simp [S, Finset.sum_apply, apply_ite]
    apply Finset.sum_congr rfl
    intro i _
    cases h : s i <;> simp [h]
  apply (mul_left_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity))
  rw [← integral_const_mul]
  change (∫ w, (2:ℝ)^n * signMean peak (List.ofFn (d w)) 0 ∂μ) = _
  simp_rw [H]
  rw [integral_finset_sum _ fun s _ => hs s]
  simp_rw [show ∀ s, (∫ w, S s w ∂μ) = _ from fun s => ghost_sign_invariance ν s g hm]
  simp [μ, Fintype.card_fun]

private theorem integral_pull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    (g : B → ℝ) (hg : Measurable g) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have H := integral_map (μ := μ) (f := g) hf.measurable.aemeasurable
    (hf.map_eq ▸ hg.aestronglyMeasurable)
  rwa [hf.map_eq, eq_comm] at H

/-- A genuine fixed unit-direction test for independent centered coordinates.
The exact directional second moment also holds without the unit constraint. -/
theorem iid_direction_second (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hL : MemLp (fun x : ℝ => x) 2 ν) (hc : ∫ x : ℝ, x ∂ν = 0)
    (v : J → ℝ) :
    (∫ r, (dot r v)^2 ∂Measure.pi (fun _ : J => ν)) =
      energy v * ∫ x : ℝ, x^2 ∂ν := by
  classical
  let μ := Measure.pi (fun _ : J => ν)
  let X := fun (j : J) (r : J → ℝ) => v j * r j
  have hcoord (j : J) : MemLp (fun r : J → ℝ => r j) 2 μ :=
    hL.comp_measurePreserving (iid_coordinate ν j)
  have hx (j : J) : MemLp (X j) 2 μ := (hcoord j).const_mul _
  have hmean (j : J) : (∫ r : J → ℝ, r j ∂μ) = 0 :=
    (integral_pull (iid_coordinate ν j) id measurable_id).trans hc
  have hxm (j : J) : (∫ r, X j r ∂μ) = 0 := by
    simp only [X,integral_const_mul,hmean,mul_zero]
  have h₂ (j : J) : (∫ r : J → ℝ, (r j)^2 ∂μ) = ∫ x : ℝ, x^2 ∂ν :=
    integral_pull (iid_coordinate ν j) _ (measurable_id.pow_const 2)
  have hind : iIndepFun (fun (j : J) (r : J → ℝ) => r j) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (measurable_pi_apply j).aemeasurable)).2
    change Measure.map id μ = Measure.pi (fun j => μ.map (fun r : J → ℝ => r j))
    rw [Measure.map_id]
    change Measure.pi (fun _ : J => ν) = _
    congr 1
    funext j
    exact (iid_coordinate ν j).map_eq.symm
  have hvar := IndepFun.variance_sum (s := Finset.univ) (X := X) (fun j _ => hx j)
    (fun i _ j _ hij => (hind.indepFun hij).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id))
  have hsum := memLp_finset_sum' Finset.univ (fun j _ => hx j)
  rw [variance_def' hsum] at hvar
  have h0 : (∫ r, (∑ j, X j) r ∂μ)=0 := by
    simp_rw [Finset.sum_apply]
    rw [integral_finset_sum _ (fun j _ => (hx j).integrable one_le_two)]
    simp [hxm]
  simp only [h0,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero] at hvar
  simp only [X,variance_mul,variance_def' (hcoord _),hmean,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero, Pi.pow_apply,h₂] at hvar
  simpa [dot, energy, Finset.sum_mul,μ,mul_comm] using hvar

private theorem le_signMean_peak {T : Type*} [Fintype T] [Nonempty T]
    (vs : List (T → ℝ)) (a : T → ℝ) (t : T) : a t ≤ signMean peak vs a := by
  induction vs generalizing a with
  | nil => exact Finset.le_sup' a (Finset.mem_univ t)
  | cons r rs ih =>
    have hp := ih (a+r)
    have hm := ih (a-r)
    simp only [Pi.add_apply,Pi.sub_apply] at hp hm
    simp only [signMean]
    linarith

theorem paired_symmetrization {R T : Type*} [MeasurableSpace R] {n : ℕ}
    [Fintype T] [Nonempty T] (ν : Measure R) [IsProbabilityMeasure ν]
    (g : T → R → ℝ) (hm : ∀ t, Measurable (g t)) (hi : ∀ t, Integrable (g t) ν)
    (b : ℝ) (hb : ∀ t, (∫ r, g t r ∂ν) ≤ b) :
    (∫ a : Fin n → R, peak (fun t => ∑ i, g t (a i)) ∂Measure.pi (fun _ => ν)) ≤
      n*b + ∫ w : Fin n → R × R, signMean peak
        (List.ofFn fun i t => g t (w i).1 - g t (w i).2) 0
        ∂Measure.pi (fun _ : Fin n => ν.prod ν) := by
  classical
  let μ := Measure.pi (fun _ : Fin n => ν)
  let G := fun (t : T) (x : Fin n → R) => ∑ i, g t (x i)
  have hgm t : Measurable (G t) := Finset.measurable_sum _ fun i _ =>
    (hm t).comp (measurable_pi_apply i)
  have hgi t : Integrable (G t) μ := integrable_finset_sum _ fun i _ =>
    ((iid_coordinate ν i).integrable_comp (hm t).aestronglyMeasurable).2 (hi t)
  have hgb t : (∫ x, G t x ∂μ) ≤ n*b := by
    dsimp [G]
    have hi' (i : Fin n) : Integrable (fun x : Fin n → R => g t (x i)) μ :=
      ((iid_coordinate ν i).integrable_comp (hm t).aestronglyMeasurable).2 (hi t)
    rw [integral_finset_sum _ (fun i _ => hi' i)]
    have hval (i : Fin n) : (∫ x : Fin n → R, g t (x i) ∂μ) = ∫ r, g t r ∂ν :=
      integral_pull (iid_coordinate ν i) _ (hm t)
    simp only [hval,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb t) (by positivity)
  let F := fun p : (Fin n → R) × (Fin n → R) => peak (fun t => G t p.1-G t p.2)
  have hf : Integrable F (μ.prod μ) := by
    apply integrable_peak
    · intro t
      exact ((hgm t).comp measurable_fst).sub ((hgm t).comp measurable_snd)
    · intro t
      have hf' : MeasurePreserving Prod.fst (μ.prod μ) μ := ⟨measurable_fst, by simp⟩
      have hs' : MeasurePreserving Prod.snd (μ.prod μ) μ := ⟨measurable_snd, by simp⟩
      exact ((hf'.integrable_comp (hgm t).aestronglyMeasurable).2 (hgi t)).sub
        ((hs'.integrable_comp (hgm t).aestronglyMeasurable).2 (hgi t))
  have hp (x : Fin n → R) : peak (fun t => G t x) ≤ n*b + ∫ y, F (x,y) ∂μ := by
    have h := ghost_sample_at μ G hgm hgi x
    apply Finset.sup'_le Finset.univ_nonempty
    intro t _
    have ht := Finset.le_sup' (fun s => G s x - ∫ z, G s z ∂μ) (Finset.mem_univ t)
    change G t x - (∫ z, G t z ∂μ) ≤ peak _ at ht
    dsimp [F]
    linarith only [ht,h,hgb t]
  have H := integral_mono (integrable_peak μ G hgm hgi)
    ((integrable_const (n*b)).add hf.integral_prod_left) hp
  simp only [Pi.add_apply] at H
  rw [integral_add (integrable_const _) hf.integral_prod_left,integral_const,
    measureReal_univ_eq_one,one_smul,←integral_prod F hf] at H
  rw [integrated_ghost_signs ν g hm hi]
  apply H.trans_eq
  congr 1
  rw [← (measurePreserving_arrowProdEquivProdArrow R R (Fin n)
    (fun _ => ν) (fun _ => ν)).integral_comp' F]
  apply integral_congr_ae
  filter_upwards [] with w
  apply congrArg peak
  funext t
  simp [F,G,Finset.sum_sub_distrib,MeasurableEquiv.arrowProdEquivProdArrow,
    Equiv.arrowProdEquivProdArrow]

private theorem dot_memLp {ν : Measure (J → ℝ)} (hL : ∀ j, MemLp (fun x : J → ℝ => x j) 2 ν)
    (v : J → ℝ) : MemLp (fun r => dot r v) 2 ν := by
  apply memLp_finset_sum
  intro j _
  simpa only [mul_comm] using (hL j).const_mul (v j)

/-- Uniform estimate for every finite family of test vectors under a true iid
matrix law. Arbitrarily heavy-tailed centered entries with finite variance
are covered. The symmetrization contribution here has constant two. -/
theorem finite_directions {T : Type*} [Fintype T] [Nonempty T] {n : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hL : MemLp (fun x : ℝ => x) 2 ν)
    (hc : ∫ x : ℝ, x ∂ν = 0) (τ : ℝ) (ht : 0 ≤ τ) (h₂ : (∫ x : ℝ, x^2 ∂ν) ≤ τ^2)
    (v : T → J → ℝ) (hu : ∀ t, energy (v t) ≤ 1) :
    (∫ a : Fin n → J → ℝ, peak (fun t => ∑ i, |dot (a i) (v t)|)
      ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : J => ν))) ≤
      n * τ + 2 * sqrt ((n:ℝ) * Fintype.card J) * τ := by
  let ρ := Measure.pi (fun _ : J => ν)
  letI : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J => ν)))
  let μ := Measure.pi (fun _ : Fin n => ρ.prod ρ)
  letI : IsProbabilityMeasure (ρ.prod ρ) := Measure.prod.instIsProbabilityMeasure ρ ρ
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => ρ.prod ρ)
  let g := fun t (r : J → ℝ) => |dot r (v t)|
  have hm t : Measurable (g t) := by dsimp [g,dot]; fun_prop
  have hcoord (j : J) : MemLp (fun r : J → ℝ => r j) 2 ρ :=
    hL.comp_measurePreserving (iid_coordinate ν j)
  have hg t : MemLp (g t) 2 ρ := (dot_memLp hcoord _).norm
  have hmean t : (∫ r, g t r ∂ρ) ≤ τ := by
    have h := variance_nonneg (g t) ρ
    rw [variance_def' (hg t)] at h
    change 0 ≤ (∫ r, |dot r (v t)|^2 ∂ρ) - (∫ r, g t r ∂ρ)^2 at h
    simp_rw [sq_abs] at h
    rw [show (∫ r, dot r (v t)^2 ∂ρ) = _ from iid_direction_second ν hL hc (v t)] at h
    have hu' := mul_le_mul_of_nonneg_right (hu t) (integral_nonneg (μ := ν) fun x : ℝ => sq_nonneg x)
    rw [one_mul] at hu'
    apply (sq_le_sq₀ (integral_nonneg fun _ => abs_nonneg _) ht).mp
    linarith
  have H := paired_symmetrization (n := n) ρ g hm (fun t => (hg t).integrable one_le_two) τ hmean
  let A := fun (w : Fin n → (J → ℝ) × (J → ℝ)) i => (w i).1
  let B := fun (w : Fin n → (J → ℝ) × (J → ℝ)) i => (w i).2
  have hV (j : J) : (∫ r : J → ℝ, (r j)^2 ∂ρ) ≤ τ^2 :=
    (integral_pull (iid_coordinate ν j) (fun r : ℝ => r^2) (measurable_id.pow_const 2)).le.trans h₂
  have bound (p : (Fin n → (J → ℝ) × (J → ℝ)) → Fin n → J → ℝ)
      (hp : ∀ i, MeasurePreserving (fun w => p w i) μ ρ) :=
    random_signed_rows_integrable_bound μ p τ ht
      (fun i j => (measurable_pi_apply j).comp (hp i).measurable)
      (fun i j => (hcoord j).comp_measurePreserving (hp i))
      (fun i j => (integral_pull (hp i) (fun r : J → ℝ => (r j)^2)
        ((measurable_pi_apply j).pow_const 2)).le.trans (hV j))
  obtain ⟨ha,ha'⟩ := bound A (first_copy ρ)
  obtain ⟨hb,hb'⟩ := bound B (second_copy ρ)
  let F := fun w : Fin n → (J → ℝ) × (J → ℝ) => signMean peak
    (List.ofFn fun i t => g t (w i).1 - g t (w i).2) 0
  have hnon (w) : 0 ≤ F w := le_signMean_peak _ 0 (Classical.choice ‹Nonempty T›)
  have hpair (w) : F w ≤ signMean length₂ (List.ofFn (A w)) 0 +
      signMean length₂ (List.ofFn (B w)) 0 := by
    simpa [F,g,A,B,List.map_ofFn,Function.comp_def] using ghost_contracted_rows (List.ofFn w) v hu
  have hI := integral_mono_of_nonneg (ae_of_all μ hnon) (ha.add hb) (ae_of_all μ hpair)
  simp only [Pi.add_apply,integral_add ha hb] at hI
  change _ ≤ n*τ + ∫ w, F w ∂μ at H
  linarith only [H,hI,ha',hb']

/-- The full 2-to-1 operator norm written as the supremum on the closed
Euclidean unit ball. -/
noncomputable def normTwoOne {n : ℕ} (A : Fin n → J → ℝ) : ℝ :=
  ⨆ u : {v : J → ℝ // energy v ≤ 1}, ∑ i, |dot (A i) u.1|

private theorem coordinate_unit (v : J → ℝ) (hu : energy v ≤ 1) (j : J) : |v j| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  exact (Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hu

private theorem cost_le {n : ℕ} (A : Fin n → J → ℝ) (v : J → ℝ) (hu : energy v ≤ 1) :
    (∑ i, |dot (A i) v|) ≤ ∑ i, ∑ j, |A i j| := by
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs (fun j => A i j * v j) _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (coordinate_unit v hu j) (abs_nonneg _)).trans_eq (mul_one _)

/-- Unrestricted finite-variance residual-matrix estimate. The finite
Rademacher bound passes to the entire unit ball through a deterministic
countable dense set and monotone convergence. -/
theorem expected_normTwoOne {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hL : MemLp (fun x : ℝ => x) 2 ν) (hc : ∫ x : ℝ, x ∂ν = 0)
    (τ : ℝ) (ht : 0 ≤ τ) (h₂ : (∫ x : ℝ, x^2 ∂ν) ≤ τ^2) :
    (∫ a : Fin n → J → ℝ, normTwoOne a
      ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : J => ν))) ≤
      n * τ + 2 * sqrt ((n:ℝ) * Fintype.card J) * τ := by
  classical
  let ρ := Measure.pi (fun _ : J => ν)
  letI : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J => ν)))
  let μ := Measure.pi (fun _ : Fin n => ρ)
  let S : Set (J → ℝ) := {v | energy v ≤ 1}
  let U := ↥S
  letI : TopologicalSpace U := inferInstanceAs (TopologicalSpace ↥S)
  letI : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology S
  haveI : Nonempty U := ⟨⟨0,by change energy (0 : J → ℝ) ≤ 1; simp [energy]⟩⟩
  haveI : Nonempty {v : J → ℝ // energy v ≤ 1} := ‹Nonempty U›
  let u := TopologicalSpace.denseSeq U
  let f := fun (a : Fin n → J → ℝ) (v : U) => ∑ i, |dot (a i) v.1|
  let M := fun (a : Fin n → J → ℝ) => ∑ i, ∑ j, |a i j|
  let F := fun (k : ℕ) (a : Fin n → J → ℝ) => peak (fun j : Fin (k+1) => f a (u j.val))
  let L := fun (a : Fin n → J → ℝ) => ⨆ k, F k a
  have hM (a) (v : U) : f a v ≤ M a := cost_le a _ v.2
  have hF (k a) : F k a ≤ M a :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ => hM a _
  have hfb (a) : BddAbove (Set.range (fun k => F k a)) := ⟨M a,fun _ ⟨k,hk⟩ => hk ▸ hF k a⟩
  have hfv (k : ℕ) (j : Fin (k+1)) (a) : f a (u j.val) ≤ F k a :=
    Finset.le_sup' (fun l : Fin (k+1) => f a (u l.val)) (Finset.mem_univ j)
  have hmono (a) : Monotone (fun k => F k a) := by
    intro k l hkl
    apply Finset.sup'_le Finset.univ_nonempty
    intro j _
    exact hfv l ⟨j.val,by omega⟩ a
  have hfeq (a) : normTwoOne a = L a := by
    apply le_antisymm
    · apply ciSup_le
      intro v
      have hc' : Continuous (f a) := by
        apply continuous_finset_sum
        intro i _
        apply Continuous.abs
        apply continuous_finset_sum
        intro j _
        exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
      apply (TopologicalSpace.denseRange_denseSeq U).induction_on (p := fun v => f a v ≤ L a)
        v (isClosed_le hc' continuous_const)
      intro k
      exact (hfv k ⟨k, Nat.lt_succ_self _⟩ a).trans (le_ciSup (hfb a) k)
    · apply ciSup_le
      intro k
      apply Finset.sup'_le Finset.univ_nonempty
      intro j _
      have hb : BddAbove (Set.range (f a)) := ⟨M a, fun _ ⟨v,hv⟩ => hv ▸ hM a v⟩
      exact le_ciSup hb (u j.val)
  have hfm (k : ℕ) : Measurable (F k) := by
    have h : F k = Finset.univ.sup' Finset.univ_nonempty
        (fun (j : Fin (k+1)) a => f a (u j.val)) := by
      funext a
      simp [F,peak,Finset.sup'_apply]
    rw [h]
    apply Finset.measurable_sup'
    intro j _
    dsimp [f,dot]
    fun_prop
  have hnon (k : ℕ) (a) : 0 ≤ F k a :=
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans (hfv k 0 a)
  have hMi : Integrable M μ := by
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    exact ((hL.comp_measurePreserving ((iid_coordinate ν j).comp (iid_coordinate ρ i))).integrable one_le_two).abs
  have hFi (k) : Integrable (F k) μ := hMi.mono' (hfm k).aestronglyMeasurable
    (ae_of_all μ fun a => by simpa [Real.norm_eq_abs,abs_of_nonneg (hnon k a)] using hF k a)
  have hLi : Integrable L μ := by
    apply hMi.mono' (Measurable.iSup hfm).aestronglyMeasurable
    apply ae_of_all
    intro a
    have hp : 0 ≤ L a := (hnon 0 a).trans (le_ciSup (hfb a) 0)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact ciSup_le (fun k => hF k a)
  have hlim := integral_tendsto_of_tendsto_of_monotone hFi hLi (ae_of_all μ hmono)
    (ae_of_all μ fun a => tendsto_atTop_ciSup (hmono a) (hfb a))
  simp_rw [hfeq]
  apply le_of_tendsto' hlim
  intro k
  exact finite_directions ν hL hc τ ht h₂ (fun j : Fin (k+1) => (u j.val).1)
    (fun j => (u j.val).2)

theorem direction_le_normTwoOne {n : ℕ} (A : Fin n → J → ℝ) (v : J → ℝ)
    (hu : energy v ≤ 1) : (∑ i, |dot (A i) v|) ≤ normTwoOne A := by
  let f := fun u : {v : J → ℝ // energy v ≤ 1} => ∑ i, |dot (A i) u.1|
  have hb : BddAbove (Set.range f) := by
    refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
    rintro _ ⟨u,rfl⟩
    exact cost_le A u.1 u.2
  exact le_ciSup hb (⟨v,hu⟩ : {v : J → ℝ // energy v ≤ 1})

theorem normTwoOne_measurable {n : ℕ} : Measurable (normTwoOne : (Fin n → J → ℝ) → ℝ) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup
  · intro A
    refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
    rintro _ ⟨u,rfl⟩
    exact cost_le A u.1 u.2
  · intro u
    apply Continuous.lowerSemicontinuous
    unfold dot
    fun_prop

theorem normTwoOne_integrable {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => x) ν) :
    Integrable (normTwoOne : (Fin n → J → ℝ) → ℝ)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : J => ν))) := by
  let ρ := Measure.pi (fun _ : J => ν)
  letI : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J => ν)))
  let μ := Measure.pi (fun _ : Fin n => ρ)
  let M := fun a : Fin n → J → ℝ => ∑ i, ∑ j, |a i j|
  have hMi : Integrable M μ := by
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    exact ((((iid_coordinate ν j).comp (iid_coordinate ρ i)).integrable_comp
      measurable_id.aestronglyMeasurable).2 h).abs
  apply hMi.mono' normTwoOne_measurable.aestronglyMeasurable
  apply ae_of_all
  intro a
  have hu : energy (0 : J → ℝ) ≤ 1 := by simp [energy]
  have h0 : 0 ≤ normTwoOne a := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans
    (direction_le_normTwoOne a 0 hu)
  haveI : Nonempty {v : J → ℝ // energy v ≤ 1} := ⟨⟨0,hu⟩⟩
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  exact ciSup_le (fun u => cost_le a u.1 u.2)

/-- A direct transfer of the clipped, bad-set objective through an actual
matrix coupling. Only the marginal law of its difference is prescribed. -/
theorem expected_clipped_transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (A B : Ω → Fin n → J → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hL : MemLp (fun x : ℝ => x) 2 ν) (hc : ∫ x : ℝ, x ∂ν = 0)
    (τ : ℝ) (ht : 0 ≤ τ) (h₂ : (∫ x : ℝ, x^2 ∂ν) ≤ τ^2)
    (hAB : MeasurePreserving (fun w i j => A w i j - B w i j) μ
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : J => ν))))
    (hA : Measurable A) (hB : Measurable B)
    (S : Set (J → ℝ)) (hne : S.Nonempty) (hu : ∀ v ∈ S, energy v ≤ 1)
    {D : ℝ} (hD : 0 ≤ D) :
    (∫ w, |Shape.worstLoss S D (A w) - Shape.worstLoss S D (B w)| ∂μ) ≤
      n * τ + 2 * sqrt ((n:ℝ) * Fintype.card J) * τ := by
  let E := fun w i j => A w i j - B w i j
  have hI : Integrable (fun w => normTwoOne (E w)) μ :=
    (hAB.integrable_comp normTwoOne_measurable.aestronglyMeasurable).2
      (normTwoOne_integrable ν (hL.integrable one_le_two))
  have hd (w) : |Shape.worstLoss S D (A w) - Shape.worstLoss S D (B w)| ≤ normTwoOne (E w) :=
    Shape.worstLoss_transfer S hne hD (A w) (B w) _ (fun v hv =>
      direction_le_normTwoOne (E w) v (hu v hv))
  have hm := BoundedDifferences.worstLoss_measurable S hD (I := Fin n)
  have hcost : Integrable (fun w => |Shape.worstLoss S D (A w) - Shape.worstLoss S D (B w)|) μ :=
    hI.mono' (((hm.comp hA).sub (hm.comp hB)).abs.aestronglyMeasurable)
      (ae_of_all μ fun w => by simpa only [Real.norm_eq_abs,abs_abs] using hd w)
  apply (integral_mono hcost hI hd).trans
  rw [show (∫ w, normTwoOne (E w) ∂μ) = _ from integral_pull hAB normTwoOne normTwoOne_measurable]
  exact expected_normTwoOne ν hL hc τ ht h₂

end GameUniqueness.Residual
