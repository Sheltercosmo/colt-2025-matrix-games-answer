import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Prod
import MatrixGames.IndependentRowCertificateBounds
import MatrixGames.HalfNormalStrategyNorm

/-! Independent coordinates and bounded differences, proved by integrating
out one coordinate at a time. The constants below suffice for fixed-precision
exponential concentration. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators

namespace GameUniqueness.BoundedDifferences

private theorem integrable_bdd {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hm : Measurable f) {M : ℝ}
    (h : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ h)

private theorem exp_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hm : Measurable f) {M : ℝ}
    (h : ∀ x, |f x| ≤ M) (t : ℝ) : Integrable (fun x => exp (t * f x)) μ := by
  apply integrable_bdd μ _ (measurable_const.mul hm).exp (M := exp (|t| * M))
  intro x
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  calc t * f x ≤ |t * f x| := le_abs_self _
       _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

private theorem mean_bdd {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (ae_of_all _ h)

private theorem exp_secant {u d : ℝ} (hd : 0 < d) (hu : |u| ≤ d) (t : ℝ) :
    exp (t*u) ≤ cosh (t*d) + ((exp (t*d)-exp (-(t*d)))/(2*d))*u := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hu
  let a := (d+u)/(2*d)
  let b := (d-u)/(2*d)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (t*d)) (Set.mem_univ (-(t*d))) ha hb hab
  simp only [smul_eq_mul] at h
  have H : a*(t*d)+b*(-(t*d)) = t*u := by dsimp [a,b]; field_simp; ring
  rw [H] at h
  apply h.trans_eq
  rw [cosh_eq]
  dsimp [a,b]
  field_simp
  ring

theorem bounded_centered_mgf {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hm : Measurable f)
    {d : ℝ} (hd : 0 < d) (hb : ∀ x, |f x| ≤ d) (hz : ∫ x, f x ∂μ = 0) (t : ℝ) :
    (∫ x, exp (t*f x) ∂μ) ≤ exp ((d*t)^2/2) := by
  let k := (exp (t*d)-exp (-(t*d)))/(2*d)
  have hi := integrable_bdd μ f hm hb
  calc
    _ ≤ ∫ x, cosh (t*d) + k * f x ∂μ := integral_mono
      (exp_integrable μ f hm hb t) ((integrable_const _).add (hi.const_mul k))
      (fun x => exp_secant hd (hb x) t)
    _ = cosh (t*d) := by
      rw [integral_add (integrable_const _) (hi.const_mul k), integral_const_mul, hz]
      simp
    _ ≤ exp ((d*t)^2/2) := by simpa [mul_comm t d] using Real.cosh_le_exp_half_sq (t*d)

private theorem mean_sub_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    {d : ℝ} (h : ∀ x, |f x - g x| ≤ d) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ d := by
  rw [← integral_sub hf hg]
  exact mean_bdd μ _ h

/-- Fubini step for a bounded test. The outer marginal already satisfies an
MGF bound and varying the last coordinate costs at most d. -/
theorem prod_step {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X × Y → ℝ) (hm : Measurable f) (M : ℝ) (hM : ∀ z, |f z| ≤ M)
    {d : ℝ} (hd : 0 < d) (hosc : ∀ x y y', |f (x,y)-f (x,y')| ≤ d)
    (c t K : ℝ) (hg : (∫ x, exp (t * ((∫ y, f (x,y) ∂ν) - c)) ∂μ) ≤ K) :
    (∫ z, exp (t*(f z-c)) ∂μ.prod ν) ≤ K * exp ((d*t)^2/2) := by
  let g := fun x => ∫ y, f (x,y) ∂ν
  have hgm : Measurable g := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hgb (x) : |g x| ≤ M := mean_bdd ν _ (fun y => hM (x,y))
  have shifted {a b : ℝ} (ha : |a| ≤ M) : |a-b| ≤ M+|b| :=
    (abs_sub a b).trans (add_le_add_right ha _)
  have hI := exp_integrable (μ.prod ν) (fun z => f z - c) (hm.sub_const _) (fun z => shifted (hM z)) t
  have hgI := exp_integrable μ (fun x => g x - c) (hgm.sub_const _) (fun x => shifted (hgb x)) t
  rw [integral_prod _ hI]
  calc
    _ ≤ ∫ x, exp (t*(g x - c)) * exp ((d*t)^2/2) ∂μ := by
      apply integral_mono hI.integral_prod_left (hgI.mul_const _)
      intro x
      let Yx := fun y => f (x,y)-g x
      have hym : Measurable (fun y => f (x,y)) := hm.comp measurable_prodMk_left
      have hyI := integrable_bdd ν _ hym (fun y => hM (x,y))
      have hyb (y) : |Yx y| ≤ d := by
        have H := mean_sub_bound ν (fun _ => f (x,y)) (fun z => f (x,z))
          (integrable_const _) hyI (h := fun z => hosc x y z)
        simpa [Yx,g] using H
      have hyz : ∫ y, Yx y ∂ν = 0 := by
        dsimp [Yx,g]
        rw [integral_sub hyI (integrable_const _)]
        simp
      have hy := bounded_centered_mgf ν Yx (hym.sub_const _) hd hyb hyz t
      have heq (y) : exp (t*(f (x,y)-c)) = exp (t*(g x - c)) * exp (t*Yx y) := by
        rw [← exp_add]
        congr 1
        dsimp [Yx]
        ring
      simp_rw [heq,integral_const_mul]
      exact mul_le_mul_of_nonneg_left hy (exp_pos _).le
    _ ≤ K * exp ((d*t)^2/2) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hg (exp_pos _).le

theorem iid_mgf {R : Type*} [MeasurableSpace R] (ν : Measure R) [IsProbabilityMeasure ν]
    {d : ℝ} (hd : 0 < d) :
    ∀ {n : ℕ} (f : (Fin n → R) → ℝ) (M : ℝ), Measurable f →
    (∀ x, |f x| ≤ M) → (∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ d) →
    ∀ t, (∫ x, exp (t*(f x - ∫ y, f y ∂Measure.pi (fun _ : Fin n => ν)))
        ∂Measure.pi (fun _ : Fin n => ν)) ≤ exp (n*(d*t)^2/2) := by
  intro n
  induction n with
  | zero =>
    intro f _ _ _ _ t
    have hf : f = fun _ => f (fun i => Fin.elim0 i) :=
      funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [hf]
    simp
  | succ n ih =>
    intro f M hm hM osc t
    let μ := Measure.pi (fun _ : Fin n => ν)
    let join : ((Fin n → R) × R) → (Fin (n+1) → R) :=
      fun z => Fin.cons (α := fun _ => R) z.2 z.1
    have hj : Measurable join := by
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa [join] using (measurable_snd : Measurable (@Prod.snd (Fin n → R) R))
      · simpa [join] using (measurable_pi_apply k).comp
          (measurable_fst : Measurable (@Prod.fst (Fin n → R) R))
    let F := fun z => f (join z)
    have hF : Measurable F := hm.comp hj
    let g := fun x => ∫ y, F (x,y) ∂ν
    have hgm : Measurable g := hF.stronglyMeasurable.integral_prod_right'.measurable
    have hgb (x) : |g x| ≤ M := mean_bdd ν _ (fun y => hM _)
    have hfib (x) : Integrable (fun y => F (x,y)) ν :=
      integrable_bdd ν _ (hF.comp measurable_prodMk_left) (fun y => hM _)
    have hosc (x) (y y' : R) : |F (x,y)-F (x,y')| ≤ d := by
      apply osc 0
      intro j
      refine Fin.cases (by simp) (fun k h => ?_) j
      simp [join]
    have hrest (i : Fin n) (x y : Fin n → R) (hxy : ∀ j, j ≠ i → x j = y j) :
        |g x-g y| ≤ d := by
      apply mean_sub_bound ν _ _ (hfib x) (hfib y)
      intro z
      apply osc i.succ
      intro j
      refine Fin.cases (by simp [join]) (fun k hk => ?_) j
      simp only [join, Fin.cons_succ]
      exact hxy k (fun h => hk (congrArg Fin.succ h))
    have changeMeasure (u : (Fin (n+1) → R) → ℝ) (hu : Measurable u) :
        ∫ x, u x ∂Measure.pi (fun _ : Fin (n+1) => ν) = ∫ z, u (join z) ∂μ.prod ν := by
      have hp := iid_delete_chart ν (0 : Fin (n+1))
      have hh := integral_map (μ := Measure.pi (fun _ : Fin (n+1) => ν))
        (f := fun z => u (join z)) hp.measurable.aemeasurable (hu.comp hj).aestronglyMeasurable
      rw [hp.map_eq] at hh
      simpa only [join, Fin.zero_succAbove, ← Fin.tail_def, Fin.cons_self_tail] using hh.symm
    have hmean : ∫ x, f x ∂Measure.pi (fun _ : Fin (n+1) => ν) = ∫ x, g x ∂μ := by
      rw [changeMeasure f hm]
      exact integral_prod F (integrable_bdd _ F hF (fun z => hM _))
    rw [hmean, changeMeasure _ (measurable_const.mul (hm.sub_const _)).exp]
    apply (prod_step μ ν F hF M (fun _ => hM _) hd hosc _ t _ (ih g M hgm hgb hrest t)).trans_eq
    rw [← exp_add]
    congr 1
    push_cast
    ring

/-- Bounded differences for iid coordinates, with a common coordinate
sensitivity. This constant is sufficient for exponential fixed-precision tails. -/
theorem iid_upper_tail {R : Type*} [MeasurableSpace R] (ν : Measure R)
    [IsProbabilityMeasure ν] {n : ℕ} (f : (Fin n → R) → ℝ) (M d : ℝ)
    (hd : 0 < d) (hm : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (osc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ d)
    {ε : ℝ} (he : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin n => ν)).real
      {x | ε ≤ f x - ∫ y, f y ∂Measure.pi (fun _ : Fin n => ν)} ≤
      exp (-(ε^2)/(2*(n*d^2))) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let g := fun x => f x - ∫ y, f y ∂μ
  let c : ℝ≥0 := ⟨n*d^2,by positivity⟩
  have H : HasSubgaussianMGF g c μ := by
    constructor
    · intro t
      apply exp_integrable μ g (hm.sub_const _) (M := M + |∫ y, f y ∂μ|) _ t
      exact fun x => (abs_sub _ _).trans (add_le_add_right (hM x) _)
    · intro t
      apply (iid_mgf ν hd f M hm hM osc t).trans_eq
      congr 1
      change (n:ℝ)*(d*t)^2/2 = n*d^2*t^2/2
      ring
  exact H.measure_ge_le he

open GameUniqueness.Shape

theorem worstLoss_measurable {I J : Type*} [Fintype I] [Fintype J]
    (S : Set (J → ℝ)) {D : ℝ} (hD : 0 ≤ D) :
    Measurable (worstLoss S D : (I → J → ℝ) → ℝ) := by
  classical
  have H : (worstLoss S D : (I → J → ℝ) → ℝ) =
      fun A => ⨅ x : S, lossSum D A x := by
    funext A
    change sInf _ = sInf _
    congr 1
    ext a
    exact ⟨fun ⟨x,hx,ha⟩ => ⟨⟨x,hx⟩,ha⟩, fun ⟨x,ha⟩ => ⟨x,x.2,ha⟩⟩
  rw [H]
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_ciInf
  · intro A
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact Finset.sum_nonneg fun i _ => le_min hD (le_max_right _ _)
  · intro x
    apply Continuous.upperSemicontinuous
    unfold lossSum clip GameUniqueness.rowPay
    fun_prop

theorem worstLoss_bounded {I J : Type*} [Fintype I] [Fintype J] (S : Set (J → ℝ))
    (hne : S.Nonempty) {D : ℝ} (hD : 0 ≤ D) (A : I → J → ℝ) :
    |worstLoss S D A| ≤ (Fintype.card I : ℝ)*D := by
  have hnon : ∀ y ∈ lossSum D A '' S, 0 ≤ y := by
    rintro _ ⟨x,_,rfl⟩
    exact Finset.sum_nonneg fun i _ => le_min hD (le_max_right _ _)
  unfold worstLoss
  rw [abs_of_nonneg (le_csInf (hne.image (lossSum D A)) hnon)]
  obtain ⟨x,hx⟩ := hne
  apply (csInf_le (show BddBelow (lossSum D A '' S) from ⟨0,hnon⟩) (show
    lossSum D A x ∈ lossSum D A '' S from ⟨x,hx,rfl⟩)).trans
  calc
    lossSum D A x ≤ ∑ _ : I, D := Finset.sum_le_sum fun _ _ => min_le_left .. 
    _ = _ := by simp

/-- Probability upgrade in the shape theorem. The row law may have arbitrary
tails. Any nonempty set of directions is allowed. Only the lower bound for
the mean of the clipped objective is left for the comparison argument. -/
theorem worstLoss_lower_tail {J : Type*} [Fintype J] (ν : Measure (J → ℝ))
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) (S : Set (J → ℝ)) (hne : S.Nonempty)
    (D a gap : ℝ) (hD : 0 < D) (hgap : 0 ≤ gap)
    (hmean : (n:ℝ)*(a+gap) ≤ ∫ A, worstLoss S D A ∂Measure.pi (fun _ : Fin n => ν)) :
    (Measure.pi (fun _ : Fin n => ν)).real {A | worstLoss S D A ≤ (n:ℝ)*a} ≤
      exp (-(n:ℝ)*gap^2/(2*D^2)) := by
  classical
  let μ := Measure.pi (fun _ : Fin n => ν)
  let g : (Fin n → J → ℝ) → ℝ := worstLoss S D
  have hb (A) : |(-g A)| ≤ (n:ℝ)*D := by
    simpa [g] using worstLoss_bounded S hne hD.le A
  have hm : Measurable g := worstLoss_measurable S hD.le
  have ho (i : Fin n) (x y : Fin n → J → ℝ) (h : ∀ j ≠ i, x j = y j) :
      |-g x - -g y| ≤ D := by
    rw [show -g x - -g y = -(g x-g y) by ring,abs_neg]
    exact worstLoss_one_row S hne hD.le x y i h
  have H := iid_upper_tail ν (fun A => -g A) ((n:ℝ)*D) D hD hm.neg hb ho
    (ε := (n:ℝ)*gap) (by positivity)
  have inc : {A | g A ≤ (n:ℝ)*a} ⊆
      {A | (n:ℝ)*gap ≤ -g A - ∫ y, -g y ∂μ} := by
    intro A h
    change (n:ℝ)*gap ≤ -g A - ∫ y, -g y ∂μ
    rw [integral_neg]
    change g A ≤ (n:ℝ)*a at h
    change (n:ℝ)*(a+gap) ≤ ∫ A, g A ∂μ at hmean
    linarith
  apply ((measureReal_mono (μ := μ) inc).trans H).trans_eq
  congr 1
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end GameUniqueness.BoundedDifferences
