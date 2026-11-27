import MatrixGames.GordonGaussianInequality

/-! Replacement of all light entries on the actual finite product law. The
bound holds uniformly in the offsets supplied by the fixed heavy columns. -/
namespace GameUniqueness.LightReplacement
open MeasureTheory Real SmoothMinimax Gordon
open scoped BigOperators ENNReal
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype K]

abbrev law (K : Type*) [Fintype K] (μ : Measure ℝ) := Measure.pi fun _ : K => μ

def grid (a b : ℝ) (x : I → J → ℝ) (s : K → I → J → ℝ) (z : K → ℝ) : ℝ :=
  smoothMinMax a b (fun i j => x i j + ∑ k, s k i j*z k)

private def shifted (x v : I → J → ℝ) (t : ℝ) := fun i j => x i j + v i j*t

omit [Nonempty I] [Nonempty J] in
private theorem grid_meas (a b : ℝ) (x : I → J → ℝ) (s : K → I → J → ℝ) :
    Measurable (grid a b x s) := by
  apply (smooth_measurable a b).comp
  fun_prop

private theorem pair_int (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hr : Integrable (id : ℝ → ℝ) ρ) (hm : Integrable (id : ℝ → ℝ) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x v : I → J → ℝ) (s : K → I → J → ℝ) :
    Integrable (fun z : ℝ × (K → ℝ) => grid a b (shifted x v z.1) s z.2) (ρ.prod (law K μ)) := by
  have hp : MeasurePreserving Prod.fst (ρ.prod (law K μ)) ρ := ⟨measurable_fst,by simp⟩
  have hq : MeasurePreserving Prod.snd (ρ.prod (law K μ)) (law K μ) := ⟨measurable_snd,by simp⟩
  apply smooth_integrable _ ha hb
  · unfold shifted
    fun_prop
  · intro i j
    apply Integrable.add
    · exact (integrable_const _).add (((hp.integrable_comp hr.aestronglyMeasurable).2 hr).const_mul _)
    · apply integrable_finset_sum
      intro k _
      have pk := (Residual.iid_coordinate μ k).comp hq
      exact ((pk.integrable_comp hm.aestronglyMeasurable).2 hm).const_mul _

private theorem split {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : I → J → ℝ) (s : Fin (n+1) → I → J → ℝ) :
    (∫ z, grid a b x s z ∂law _ μ) =
      ∫ t, ∫ z, grid a b (shifted x (s 0) t) (fun k => s (Fin.succ k)) z ∂law _ μ ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  change MeasurePreserving e (μ.prod (law (Fin n) μ)) (law (Fin (n+1)) μ) at mp
  rw [←mp.map_eq,integral_map mp.measurable.aemeasurable (grid_meas a b x s).aestronglyMeasurable]
  rw [←integral_prod _ (pair_int μ μ hμ hμ ha hb x (s 0) (fun k => s (Fin.succ k)))]
  apply integral_congr_ae (.of_forall fun z => ?_)
  apply congrArg (smoothMinMax a b)
  funext i j
  simp only [grid,shifted,Fin.sum_univ_succ,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,cast_eq,Fin.cons_zero,Fin.cons_succ]
  ring

private theorem integrated_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    {C : ℝ} (h : ∀ ω, |f ω-g ω| ≤ C) : |(∫ ω, f ω ∂P)-(∫ ω, g ω ∂P)| ≤ C := by
  rw [←integral_sub hf hg]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  simpa only [Real.norm_eq_abs,integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono (hf.sub hg).norm (integrable_const C) h

private theorem head (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ)
    (hμ : Integrable (fun t : ℝ => |t|^3) μ) (hν : Integrable (fun t : ℝ => |t|^3) ν)
    (h₁ : (∫ t : ℝ, t ∂μ) = ∫ t : ℝ, t ∂ν) (h₂ : (∫ t : ℝ, t^2 ∂μ) = ∫ t : ℝ, t^2 ∂ν)
    {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (x v : I → J → ℝ) (s : K → I → J → ℝ) (hv : ∀ i j, |v i j| ≤ A) :
    |(∫ t, ∫ z, grid a b (shifted x v t) s z ∂law K ρ ∂μ)-
      (∫ t, ∫ z, grid a b (shifted x v t) s z ∂law K ρ ∂ν)| ≤
      (a+b)^2*A^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂ν)) := by
  have fu := pair_int μ ρ (lower_moments μ hμ).1 hρ ha hb x v s
  have fv := pair_int ν ρ (lower_moments ν hν).1 hρ ha hb x v s
  have eu := integral_integral_swap (f := fun t z => grid a b (shifted x v t) s z) fu
  have ev := integral_integral_swap (f := fun t z => grid a b (shifted x v t) s z) fv
  rw [eu,ev]
  apply integrated_bound _ fu.integral_prod_right fv.integral_prod_right
  intro z
  have e (t : ℝ) : grid a b (shifted x v t) s z =
      smoothMinMax a b (fun i j => (x i j+∑ k, s k i j*z k)+v i j*t) := by
    apply congrArg (smoothMinMax a b)
    funext i j
    dsimp [shifted]
    ring
  simp_rw [e]
  exact cell_replacement μ ν hμ hν h₁ h₂ ha hb hA _ v hv

/-- All independent light entries are changed, with every other entry
held fixed in the deterministic offset. The number of grid points does
not occur in the cumulative replacement error. -/
theorem fin_grid (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun t : ℝ => |t|^3) μ) (hν : Integrable (fun t : ℝ => |t|^3) ν)
    (h₁ : (∫ t : ℝ, t ∂μ) = ∫ t : ℝ, t ∂ν) (h₂ : (∫ t : ℝ, t^2 ∂μ) = ∫ t : ℝ, t^2 ∂ν)
    {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (n : ℕ) (x : I → J → ℝ) (s : Fin n → I → J → ℝ) (hs : ∀ k i j, |s k i j| ≤ A) :
    |(∫ z, grid a b x s z ∂law _ μ)-(∫ z, grid a b x s z ∂law _ ν)| ≤
    n*((a+b)^2*A^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂ν))) := by
  induction n generalizing x with
  | zero => simp [grid]
  | succ n ih =>
    let r := fun k : Fin n => s k.succ
    let E (ρ η : Measure ℝ) := ∫ t, ∫ z, grid a b (shifted x (s 0) t) r z ∂law _ η ∂ρ
    let C := (a+b)^2*A^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂ν))
    have hμ' := (lower_moments μ hμ).1
    have hν' := (lower_moments ν hν).1
    have step₁ : |E μ μ-E ν μ| ≤ C := head μ ν μ hμ' hμ hν h₁ h₂ ha hb hA x _ r (hs 0)
    have step₂ : |E ν μ-E ν ν| ≤ n*C := by
      apply integrated_bound ν (pair_int ν μ hν' hμ' ha hb x _ r).integral_prod_left
        (pair_int ν ν hν' hν' ha hb x _ r).integral_prod_left
      intro t
      exact ih (shifted x (s 0) t) r (fun k => hs k.succ)
    rw [split μ hμ' ha hb,split ν hν' ha hb]
    exact (abs_sub_le (E μ μ) (E ν μ) (E ν ν)).trans
      ((add_le_add step₁ step₂).trans_eq (by push_cast; change C + n*C = (n+1)*C; ring))

omit [Nonempty I] [Nonempty J] in
private theorem reindex (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ)
    (x : I → J → ℝ) (s : K → I → J → ℝ) :
    (∫ z, grid a b x s z ∂law _ μ) =
      ∫ z, grid a b x (fun k => s ((Fintype.equivFin K).symm k)) z ∂law _ μ := by
  let e := (Fintype.equivFin K).symm
  have mp := measurePreserving_piCongrLeft (fun _ : K => μ) e
  change MeasurePreserving _ (law _ μ) (law K μ) at mp
  rw [←mp.map_eq,integral_map mp.measurable.aemeasurable (grid_meas a b x s).aestronglyMeasurable]
  apply integral_congr_ae (.of_forall fun z => ?_)
  apply congrArg (smoothMinMax a b)
  funext i j
  congr 1
  rw [←e.sum_comp]
  simp only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply,e]

/-- The product index may be any finite set, in particular all pairs of
a row and a light column of a rectangular board. -/
theorem full_grid (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun t : ℝ => |t|^3) μ) (hν : Integrable (fun t : ℝ => |t|^3) ν)
    (h₁ : (∫ t : ℝ, t ∂μ) = ∫ t : ℝ, t ∂ν) (h₂ : (∫ t : ℝ, t^2 ∂μ) = ∫ t : ℝ, t^2 ∂ν)
    {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (x : I → J → ℝ) (s : K → I → J → ℝ) (hs : ∀ k i j, |s k i j| ≤ A) :
    |(∫ z, grid a b x s z ∂law _ μ)-(∫ z, grid a b x s z ∂law _ ν)| ≤
    Fintype.card K*((a+b)^2*A^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂ν))) := by
  rw [reindex μ a b x s,reindex ν a b x s]
  exact fin_grid μ ν hμ hν h₁ h₂ ha hb hA _ x _ (fun k => hs _)

theorem gaussian_abs_cube : Integrable (fun t : ℝ => |t|^3) GaussianCopy.γ := by
  have h := gamma_three.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [←Real.rpow_natCast] using h

private theorem powers {n : ℝ} (hn : 0 < n) :
    n^2 * n * (n^(-9/10:ℝ))^3 = n^(3/10:ℝ) := by
  rw [←pow_succ,←Real.rpow_mul_natCast hn.le,←Real.rpow_natCast n 3,←Real.rpow_add hn]
  norm_num

/-- A fixed mask of light columns, all its rows, and two arbitrary finite
possibly exponential grids. The offset may include arbitrary fixed heavy
columns. For a standardized cell law with finite third moment the resulting
expectation error is at most a constant times n^(3/10). -/
theorem fixed_mask (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun t : ℝ => |t|^3) μ) (h₁ : (∫ t : ℝ, t ∂μ) = 0)
    (h₂ : (∫ t : ℝ, t^2 ∂μ) = 1)
    {m n : ℕ} (hn : 0 < n) (hm : m ≤ 2*n) (H : Finset (Fin n))
    {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) (x : I → J → ℝ)
    (y : J → Fin m → ℝ) (w : I → Fin n → ℝ)
    (hy : ∀ j r, |y j r| ≤ L*(n:ℝ)^(-1/2:ℝ))
    (hw : ∀ i c, c ∉ H → |w i c| ≤ (n:ℝ)^(-2/5:ℝ)) :
    let s := fun (k : Fin m × ↥Hᶜ) i j => y j k.1 * w i k.2.val
    let t := B*sqrt n
    |(∫ z, grid t t x s z ∂law _ μ)-(∫ z, grid t t x s z ∂GaussianCopy.board _)| ≤
      8*B^2*L^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂GaussianCopy.γ))*(n:ℝ)^(3/10:ℝ) := by
  intro s t
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := mul_pos hB (sqrt_pos.2 hnr)
  let A := L*(n:ℝ)^(-9/10:ℝ)
  let M := (∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂GaussianCopy.γ)
  have hM : 0 ≤ M := add_nonneg (integral_nonneg fun t => by positivity)
    (integral_nonneg fun t => by positivity)
  have hA : 0 ≤ A := mul_nonneg hL (Real.rpow_nonneg hnr.le _)
  have hs (k : Fin m × ↥Hᶜ) (i : I) (j : J) : |s k i j| ≤ A := by
    rw [show s k i j = y j k.1*w i k.2 from rfl,abs_mul]
    apply (mul_le_mul (hy j k.1) (hw i k.2 (Finset.mem_compl.mp k.2.prop)) (abs_nonneg _)
      (mul_nonneg hL (Real.rpow_nonneg hnr.le _))).trans_eq
    rw [mul_assoc,←Real.rpow_add hnr]
    norm_num [A]
  have hc : (Fintype.card (Fin m × ↥Hᶜ) : ℝ) ≤ 2*(n:ℝ)^2 := by
    have h := Nat.mul_le_mul hm (Finset.card_le_univ Hᶜ)
    simp only [Fintype.card_fin] at h
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    exact_mod_cast (show m*Hᶜ.card ≤ 2*n^2 by nlinarith)
  have bound := full_grid μ GaussianCopy.γ hμ gaussian_abs_cube (h₁.trans gamma_zero.symm)
    (h₂.trans GaussianBridge.gaussian_second.2.symm) ht ht hA x s hs
  refine bound.trans ((mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (t+t)^2*A^3*M)).trans_eq ?_)
  have eu : (t+t)^2 = 4*B^2*n := by dsimp [t]; nlinarith [Real.sq_sqrt hnr.le]
  rw [eu,show A^3 = L^3*((n:ℝ)^(-9/10:ℝ))^3 by rw [←mul_pow]]
  calc
    _ = 8*B^2*L^3*M*((n:ℝ)^2*n*((n:ℝ)^(-9/10:ℝ))^3) := by ring
    _ = _ := by rw [powers hnr]

private theorem offset_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (id : ℝ → ℝ) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Ω → I → J → ℝ)
    (hx : Measurable x) (hi : ∀ i j, Integrable (fun o => x o i j) P) (s : K → I → J → ℝ) :
    Integrable (fun z : Ω × (K → ℝ) => grid a b (x z.1) s z.2) (P.prod (law K μ)) := by
  have hp : MeasurePreserving Prod.fst (P.prod (law K μ)) P := ⟨measurable_fst,by simp⟩
  have hq : MeasurePreserving Prod.snd (P.prod (law K μ)) (law K μ) := ⟨measurable_snd,by simp⟩
  apply smooth_integrable _ ha hb
  · fun_prop
  · intro i j
    apply Integrable.add ((hp.integrable_comp (hi i j).aestronglyMeasurable).2 (hi i j))
    apply integrable_finset_sum
    intro k _
    have pk := (Residual.iid_coordinate μ k).comp hq
    exact ((pk.integrable_comp hμ.aestronglyMeasurable).2 hμ).const_mul _

/-- The heavy block is sampled exactly once with its original product
law in both processes. Every light cell comes from the original law in
the first integral and from the standard Gaussian law in the second. -/
theorem full_board (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun t : ℝ => |t|^3) μ) (h₁ : (∫ t : ℝ, t ∂μ) = 0)
    (h₂ : (∫ t : ℝ, t^2 ∂μ) = 1)
    {m n : ℕ} (hn : 0 < n) (hm : m ≤ 2*n) (H : Finset (Fin n))
    {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) (d : I → J → ℝ)
    (y : J → Fin m → ℝ) (w : I → Fin n → ℝ)
    (hy : ∀ j r, |y j r| ≤ L*(n:ℝ)^(-1/2:ℝ))
    (hw : ∀ i c, c ∉ H → |w i c| ≤ (n:ℝ)^(-2/5:ℝ)) :
    let s := fun (k : Fin m × ↥Hᶜ) i j => y j k.1*w i k.2
    let x := fun (u : Fin m × ↥H → ℝ) i j => d i j + ∑ k, y j k.1*w i k.2*u k
    let t := B*sqrt n
    let f := fun z : (Fin m × ↥H → ℝ) × (Fin m × ↥Hᶜ → ℝ) => grid t t (x z.1) s z.2
    |(∫ z, f z ∂(law _ μ).prod (law _ μ))-(∫ z, f z ∂(law _ μ).prod (GaussianCopy.board _))| ≤
      8*B^2*L^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂GaussianCopy.γ))*(n:ℝ)^(3/10:ℝ) := by
  intro s x t f
  have ht : 0 < t := mul_pos hB (sqrt_pos.2 (by exact_mod_cast hn))
  have hμ' := (lower_moments μ hμ).1
  have hx : Measurable x := by unfold x; fun_prop
  have hi (i j) : Integrable (fun u => x u i j) (law _ μ) := by
    apply Integrable.add (integrable_const _)
    apply integrable_finset_sum
    intro k _
    exact (((Residual.iid_coordinate μ k).integrable_comp hμ'.aestronglyMeasurable).2 hμ').const_mul _
  have hu := offset_int (law _ μ) μ hμ' ht ht x hx hi s
  have hv := offset_int (law _ μ) GaussianCopy.γ (gamma_three.integrable (by norm_num)) ht ht x hx hi s
  rw [integral_prod f hu,integral_prod f hv]
  apply integrated_bound _ hu.integral_prod_left hv.integral_prod_left
  intro u
  exact fixed_mask μ hμ h₁ h₂ hn hm H hB hL (x u) y w hy hw

open Filter in
open scoped Topology in
/-- Dividing the fixed-law error by the target gap sqrt(n) gives the
explicit decaying power n^(-1/5). -/
theorem relative_error_zero (C : ℝ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^(3/10:ℝ)/sqrt n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1/5):ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := C)).mul h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.sqrt_eq_rpow,mul_div_assoc,←Real.rpow_sub hp]
  norm_num

private theorem expectation_sandwich {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t) (X : Ω → I → J → ℝ)
    (hm : Measurable X) (hs : Integrable (fun z => smoothMinMax t t (X z)) P) :
    let m := ∫ z, finiteMinMax (X z) ∂P
    let e := ∫ z, smoothMinMax t t (X z) ∂P
    m-log (Fintype.card I)/t ≤ e ∧ e ≤ m+log (Fintype.card J)/t := by
  have ha : 0 ≤ log (Fintype.card I)/t := div_nonneg (log_natCast_nonneg _) ht.le
  have hb : 0 ≤ log (Fintype.card J)/t := div_nonneg (log_natCast_nonneg _) ht.le
  have hi : Integrable (fun z => finiteMinMax (X z)) P := by
    apply (hs.abs.add (integrable_const (log (Fintype.card I)/t+log (Fintype.card J)/t))).mono'
      (minmax_continuous.measurable.comp hm).aestronglyMeasurable
    apply ae_of_all
    intro z
    change |finiteMinMax (X z)| ≤ |smoothMinMax t t (X z)|+_
    obtain ⟨h1,h2⟩ := smooth_minmax_bounds (X z) ht ht
    exact abs_le.mpr ⟨by linarith [neg_abs_le (smoothMinMax t t (X z))],
      by linarith [le_abs_self (smoothMinMax t t (X z))]⟩
  have lo := integral_mono (hi.sub (integrable_const (log (Fintype.card I)/t))) hs
    (fun z => (smooth_minmax_bounds (X z) ht ht).1)
  have up := integral_mono hs (hi.add (integrable_const (log (Fintype.card J)/t)))
    (fun z => (smooth_minmax_bounds (X z) ht ht).2)
  simpa only [Pi.sub_apply,Pi.add_apply,integral_sub hi (integrable_const _),
    integral_add hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] using And.intro lo up

/-- The hard finite-grid games themselves differ by the third-moment
replacement error and the logarithms of the two finite grid sizes. -/
theorem full_board_minmax (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun t : ℝ => |t|^3) μ) (h₁ : (∫ t : ℝ, t ∂μ) = 0)
    (h₂ : (∫ t : ℝ, t^2 ∂μ) = 1)
    {m n : ℕ} (hn : 0 < n) (hm : m ≤ 2*n) (H : Finset (Fin n))
    {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) (d : I → J → ℝ)
    (y : J → Fin m → ℝ) (w : I → Fin n → ℝ)
    (hy : ∀ j r, |y j r| ≤ L*(n:ℝ)^(-1/2:ℝ))
    (hw : ∀ i c, c ∉ H → |w i c| ≤ (n:ℝ)^(-2/5:ℝ)) :
    let X := fun (z : (Fin m × ↥H → ℝ) × (Fin m × ↥Hᶜ → ℝ)) i j =>
      (d i j + ∑ k, y j k.1*w i k.2*z.1 k) + ∑ k, y j k.1*w i k.2*z.2 k
    |(∫ z, finiteMinMax (X z) ∂(law _ μ).prod (law _ μ))-
      (∫ z, finiteMinMax (X z) ∂(law _ μ).prod (GaussianCopy.board _))| ≤
      8*B^2*L^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂GaussianCopy.γ))*(n:ℝ)^(3/10:ℝ) +
      (log (Fintype.card I)+log (Fintype.card J))/(B*sqrt n) := by
  intro X
  let t := B*sqrt n
  let x := fun (u : Fin m × ↥H → ℝ) i j => d i j + ∑ k, y j k.1*w i k.2*u k
  let s := fun (k : Fin m × ↥Hᶜ) i j => y j k.1*w i k.2
  have ht : 0 < t := mul_pos hB (sqrt_pos.2 (by exact_mod_cast hn))
  have hμ' := (lower_moments μ hμ).1
  have hx : Measurable x := by unfold x; fun_prop
  have hX : Measurable X := by unfold X; fun_prop
  have hi (i j) : Integrable (fun u => x u i j) (law _ μ) := by
    apply Integrable.add (integrable_const _)
    apply integrable_finset_sum
    intro k _
    exact (((Residual.iid_coordinate μ k).integrable_comp hμ'.aestronglyMeasurable).2 hμ').const_mul _
  letI : IsProbabilityMeasure (law (Fin m × ↥Hᶜ) GaussianCopy.γ) := by
    unfold law GaussianCopy.γ
    infer_instance
  have hu := expectation_sandwich ((law _ μ).prod (law _ μ)) ht X hX (offset_int (law _ μ) μ hμ' ht ht x hx hi s)
  have hv := expectation_sandwich ((law _ μ).prod (law _ GaussianCopy.γ)) ht X hX (offset_int (law _ μ) GaussianCopy.γ
    (gamma_three.integrable (by norm_num)) ht ht x hx hi s)
  have h := full_board μ hμ h₁ h₂ hn hm H hB hL d y w hy hw
  let M := 8*B^2*L^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂GaussianCopy.γ))*(n:ℝ)^(3/10:ℝ)
  change |(∫ z, smoothMinMax t t (X z) ∂(law _ μ).prod (law _ μ))-
      (∫ z, smoothMinMax t t (X z) ∂(law _ μ).prod (GaussianCopy.board _))| ≤ M at h
  change _ ≤ M+(log (Fintype.card I)+log (Fintype.card J))/t
  rw [add_div]
  obtain ⟨h₃,h₄⟩ := abs_le.mp h
  obtain ⟨u₁,u₂⟩ := hu
  obtain ⟨v₁,v₂⟩ := hv
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end GameUniqueness.LightReplacement
