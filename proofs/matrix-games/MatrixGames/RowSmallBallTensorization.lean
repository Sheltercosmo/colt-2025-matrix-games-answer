import Mathlib.MeasureTheory.Integral.Pi
import MatrixGames.BinomialSingularityTransform
import Mathlib.Tactic

/-! Tensorization at a single window radius, including a random anchor
drawn from the sample and an unrestricted common target level. -/
namespace GameUniqueness.RowSmallBallTensor
open MeasureTheory Real Set Finset
open scoped ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

private def shell (Z : Ω → ℝ) (r a : ℝ) (j : ℕ) : Set Ω :=
  {x | (j:ℝ)*r ≤ |Z x-a| ∧ |Z x-a| ≤ ((j:ℝ)+1)*r}

private theorem shell_meas {Z : Ω → ℝ} (mz : Measurable Z) (r a : ℝ) (j : ℕ) :
    MeasurableSet (shell Z r a j) :=
  (measurableSet_le (measurable_const (a := (j:ℝ)*r)) (continuous_abs.measurable.comp (mz.sub_const a))).inter
    (measurableSet_le (continuous_abs.measurable.comp (mz.sub_const a)) (measurable_const (a := ((j:ℝ)+1)*r)))

private theorem shell_prob (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) {r d : ℝ} (hr : 0≤r)
    (window : ∀ a : ℝ, P.real {x | |Z x-a| ≤ r} ≤ d) (a : ℝ) (j : ℕ) :
    P.real (shell Z r a j) ≤ 2*d := by
  have inc : shell Z r a j ⊆ {x | |Z x-(a+j*r)| ≤ r} ∪ {x | |Z x-(a-j*r)| ≤ r} := by
    rintro x ⟨l,u⟩
    rcases le_total 0 (Z x-a) with h|h
    · rw [abs_of_nonneg h] at l u
      left; change |Z x-(a+j*r)|≤r
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [abs_of_nonpos h] at l u
      right; change |Z x-(a-j*r)|≤r
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have b := (measureReal_mono inc).trans ((measureReal_union_le _ _).trans (add_le_add (window _) (window _)))
  linarith

/-- A uniform bound d on windows of radius r implies a product estimate
for a fixed target. Only the single given radius is tested. -/
theorem fixed_center (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (mz : Measurable Z)
    {r d : ℝ} (hr : 0<r) (hd : 0≤d) (window : ∀ a : ℝ, P.real {x | |Z x-a| ≤ r} ≤ d)
    (a : ℝ) (n k : ℕ) :
    (Measure.pi fun _ : Fin n => P).real {x | (∑ i, |Z (x i)-a|) ≤ (k*n:ℕ)*r} ≤
      ((2:ℝ)^k*(4*d))^n := by
  classical
  let M := k*n
  let Pn := Measure.pi fun _ : Fin n => P
  let W (j : ℕ) := (1/2:ℝ)^j
  let term (j : ℕ) := (shell Z r a j).indicator (fun _ => W j)
  let f := fun x => ∑ j ∈ range (M+1), term j x
  have wn (j) : 0≤W j := by dsimp [W]; positivity
  have tn (j x) : 0≤term j x := indicator_nonneg (fun _ _ => wn j) _
  have fi : Integrable f P := integrable_finset_sum _ fun j _ => (integrable_const _).indicator (shell_meas mz r a j)
  have fn (x) : 0≤f x := sum_nonneg fun j _ => tn j x
  have mean : (∫ x, f x ∂P) ≤ 4*d := by
    unfold f
    rw [integral_finset_sum _ (fun j _ => (integrable_const _).indicator (shell_meas mz r a j))]
    have b (j) : (∫ x, term j x ∂P) ≤ (2*d)*W j := by
      rw [integral_indicator_const _ (shell_meas mz r a j),smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (shell_prob P Z hr.le window a j) (wn j)
    apply (sum_le_sum (fun j _ => b j)).trans
    rw [←Finset.mul_sum]
    have g := geom_sum_mul (1/2:ℝ) (M+1)
    have : (∑ j ∈ range (M+1), W j) ≤ 2 := by
      dsimp only [W]; linarith only [g,show 0 ≤ (1/2:ℝ)^(M+1) by positivity]
    linarith only [mul_le_mul_of_nonneg_left this (show 0≤2*d by positivity)]
  letI : MeasureSpace Ω := ⟨P⟩
  letI : SigmaFinite (volume : Measure Ω) := inferInstanceAs (SigmaFinite P)
  let F := fun x : Fin n → Ω => ∏ i, f (x i)
  have intF : Integrable F Pn := Integrable.fintype_prod_dep (f := fun _ : Fin n => f) (fun _ => fi)
  have eF : (∫ x, F x ∂Pn)=(∫ x,f x ∂P)^n := by
    have h := integral_fintype_prod_eq_prod (Fin n) (fun _ : Fin n => f)
    change (∫ x, F x ∂Pn) = ∏ _ : Fin n, ∫ x,f x ∂P at h
    simpa using h
  have eb := mul_meas_ge_le_integral_of_nonneg (μ := Pn) (f := F)
    (ae_of_all _ fun _ => prod_nonneg fun _ _ => fn _) intF (W M)
  rw [eF] at eb
  have inc : {x : Fin n → Ω | (∑ i, |Z (x i)-a|) ≤ (M:ℝ)*r} ⊆ {x | W M ≤ F x} := by
    intro x hx
    let l := fun i => ⌊|Z (x i)-a|/r⌋₊
    have lb (i) := Nat.floor_le (div_nonneg (abs_nonneg (Z (x i)-a)) hr.le)
    have sub : ∑ i, l i ≤ M := by
      have s := sum_le_sum (s := Finset.univ) (fun i _ => lb i)
      rw [←sum_div] at s
      exact_mod_cast (s.trans ((div_le_iff₀ hr).2 hx))
    have fac (i) : W (l i)≤f (x i) := by
      have fiM : l i≤M := (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans sub
      have inside : x i∈shell Z r a (l i) := ⟨(le_div_iff₀ hr).mp (lb i),
        (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _) |>.le⟩
      exact (show W (l i)=term (l i) (x i) from (indicator_of_mem inside (fun _ => W (l i))).symm).le.trans
        (single_le_sum (f := fun j => term j (x i)) (fun j _ => tn j _) (mem_range.mpr (Nat.lt_succ_of_le fiM)))
    apply (pow_le_pow_of_le_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num) sub).trans
    dsimp only [F,W] at *
    rw [←prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun j _ => wn (l j)) (fun i _ => fac i)
  have ml := (measureReal_mono (μ := Pn) inc (measure_ne_top _ _))
  have bound := eb.trans (pow_le_pow_left₀ (integral_nonneg fn) mean n)
  apply ml.trans
  apply le_of_mul_le_mul_left (a := W M) _ (by dsimp [W]; positivity)
  apply bound.trans_eq
  have id : W M=(((2:ℝ)^k)^n)⁻¹ := by simp [W,M,pow_mul,one_div,inv_pow]
  rw [id, mul_pow ((2:ℝ)^k) (4*d),inv_mul_cancel_left₀ (by positivity)]


/-- One sampled coordinate is the target. The other n coordinates retain
the full tensorized exponent after conditioning on that coordinate. -/
theorem sampled_center (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (mz : Measurable Z)
    {r d : ℝ} (hr : 0<r) (hd : 0≤d) (window : ∀ a : ℝ, P.real {x | |Z x-a| ≤ r} ≤ d)
    (n k : ℕ) (i : Fin (n+1)) :
    (Measure.pi fun _ : Fin (n+1) => P).real {x | (∑ j, |Z (x j)-Z (x i)|) ≤ (k*n:ℕ)*r} ≤
      ((2:ℝ)^k*(4*d))^n := by
  classical
  let Q := Measure.pi fun _ : Fin n => P
  let B := ((2:ℝ)^k*(4*d))^n
  have bn : 0≤B := by dsimp [B]; positivity
  let E := {z : Ω × (Fin n → Ω) | (∑ j, |Z (z.2 j)-Z z.1|) ≤ (k*n:ℕ)*r}
  have em : MeasurableSet E := by
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_sum
    intro j _
    apply continuous_abs.measurable.comp
    apply Measurable.sub
    · exact mz.comp ((measurable_pi_apply j : Measurable (fun v : Fin n → Ω => v j)).comp measurable_snd)
    · exact mz.comp measurable_fst
  have pr : (P.prod Q) E ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply em]
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal B ∂P := by
        apply lintegral_mono
        intro a
        apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) bn).2
        exact fixed_center P Z mz hr hd window (Z a) n k
      _ = _ := by simp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) i
  have eqn : {x : Fin (n+1) → Ω | (∑ j, |Z (x j)-Z (x i)|) ≤ (k*n:ℕ)*r} = e ⁻¹' E := by
    ext x
    change (∑ j, |Z (x j)-Z (x i)|) ≤ (k*n:ℕ)*r ↔ (∑ j : Fin n, |Z (x (i.succAbove j))-Z (x i)|) ≤ (k*n:ℕ)*r
    rw [Fin.sum_univ_succAbove (fun j => |Z (x j)-Z (x i)|) i]; simp
  rw [eqn,Measure.real, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) i).measure_preimage em.nullMeasurableSet]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) bn).mp pr

private theorem l1_sample_anchor {n : ℕ} (hn : 0<n) (z : Fin (n+1) → ℝ) {a r : ℝ} (hr : 0<r)
    (energy : ∑ i, |z i-a| ≤ (n+1:ℕ)*r) :
    ∃ j, (∑ i, |z i-z j|) ≤ (4*n:ℕ)*r := by
  classical
  obtain ⟨j,jb⟩ : ∃ j, |z j-a| ≤ r := by
    by_contra! h
    have s := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (n+1))))
      Finset.univ_nonempty (f := fun _ => r) (g := fun i => |z i-a|) (fun i _ => h i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    exact (not_lt_of_ge energy) s
  refine ⟨j,?_⟩
  calc
    _ ≤ ∑ i, (|z i-a|+|z j-a|) := Finset.sum_le_sum (fun i _ => by
      simpa [abs_sub_comm a (z j)] using abs_sub_le (z i) a (z j))
    _ ≤ ((n+1:ℕ):ℝ)*r+((n+1:ℕ):ℝ)*r := by
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact add_le_add energy (mul_le_mul_of_nonneg_left jb (by positivity))
    _ ≤ _ := by
      push_cast
      have hnr : (1:ℝ)≤n := by exact_mod_cast hn
      nlinarith only [mul_le_mul_of_nonneg_right hnr hr.le]

/-- An unrestricted common target with an ℓ¹ residual budget. -/
theorem l1_free_center (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (mz : Measurable Z)
    {r d : ℝ} (hr : 0<r) (hd : 0≤d) (window : ∀ a : ℝ, P.real {x | |Z x-a| ≤ r} ≤ d)
    (n : ℕ) (hn : 0<n) :
    (Measure.pi fun _ : Fin (n+1) => P).real
      {x | ∃ a : ℝ, ∑ j, |Z (x j)-a| ≤ (n+1:ℕ)*r} ≤ (128*d)^n := by
  classical
  let Q := Measure.pi fun _ : Fin (n+1) => P
  let A := fun i : Fin (n+1) => {x : Fin (n+1) → Ω | (∑ j, |Z (x j)-Z (x i)|) ≤ (4*n:ℕ)*r}
  have inc : {x : Fin (n+1) → Ω | ∃ a : ℝ, ∑ j,|Z (x j)-a| ≤ (n+1:ℕ)*r} ⊆
      ⋃ i ∈ Finset.univ, A i := by
    rintro x ⟨a,ha⟩
    obtain ⟨j,hj⟩ := l1_sample_anchor hn (fun i => Z (x i)) hr ha
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨mem_univ j,hj⟩⟩
  have each (i) : Q.real (A i) ≤ (64*d)^n := by
    calc
      _ ≤ _ := sampled_center P Z mz hr hd window n 4 i
      _ = _ := by norm_num; ring
  have card : ((n+1:ℕ):ℝ) ≤ (2:ℝ)^n := by exact_mod_cast n.lt_two_pow_self
  calc
    _ ≤ _ := measureReal_mono (μ := Q) inc
    _ ≤ _ := measureReal_biUnion_finset_le Finset.univ A
    _ ≤ _ := sum_le_sum (fun i _ => each i)
    _ = ((n+1:ℕ):ℝ)*(64*d)^n := by simp
    _ ≤ (2:ℝ)^n*(64*d)^n := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by rw [←mul_pow]; ring

/-- Tensorization for a freely chosen target level with Euclidean squared
residual at most (n+1) r². No prefactor or condition on the target remains. -/
theorem free_center (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (mz : Measurable Z)
    {r d : ℝ} (hr : 0<r) (hd : 0≤d) (window : ∀ a : ℝ, P.real {x | |Z x-a| ≤ r} ≤ d)
    (n : ℕ) (hn : 0<n) :
    (Measure.pi fun _ : Fin (n+1) => P).real
      {x | ∃ a : ℝ, ∑ j, (Z (x j)-a)^2 ≤ (n+1:ℕ)*r^2} ≤ (128*d)^n := by
  apply (measureReal_mono (μ := Measure.pi fun _ : Fin (n+1) => P) (s₂ := {x : Fin (n+1) → Ω |
    ∃ a : ℝ, ∑ j, |Z (x j)-a| ≤ (n+1:ℕ)*r}) ?_).trans (l1_free_center P Z mz hr hd window n hn)
  rintro x ⟨a,energy⟩
  let z := fun i => Z (x i)
  change ∑ i, (z i-a)^2 ≤ (n+1:ℕ)*r^2 at energy
  refine ⟨a,?_⟩
  change ∑ i, |z i-a| ≤ (n+1:ℕ)*r
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |z i-a|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cs
  have out := cs.trans (mul_le_mul_of_nonneg_right energy (show 0≤((n+1:ℕ):ℝ) by positivity))
  nlinarith only [out,show 0≤((n+1:ℕ):ℝ)*r by positivity]

/-- Select distinct rows of a larger iid board without changing the bound. -/
theorem selected_rows {I : Type*} [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (mz : Measurable Z) {r d : ℝ} (hr : 0<r) (hd : 0≤d)
    (window : ∀ a : ℝ, P.real {x | |Z x-a| ≤ r} ≤ d)
    (n : ℕ) (hn : 0<n) (e : Fin (n+1) ↪ I) :
    (Measure.pi fun _ : I => P).real
      {x | ∃ a : ℝ, ∑ j, (Z (x (e j))-a)^2 ≤ (n+1:ℕ)*r^2} ≤ (128*d)^n := by
  let E := {x : Fin (n+1) → Ω | ∃ a : ℝ, ∑ j, (Z (x j)-a)^2 ≤ (n+1:ℕ)*r^2}
  exact (ENNReal.toReal_mono (measure_ne_top _ _) ((TieRates.iid_restrict P e).measure_preimage_le E)).trans
    (free_center P Z mz hr hd window n hn)

end GameUniqueness.RowSmallBallTensor
