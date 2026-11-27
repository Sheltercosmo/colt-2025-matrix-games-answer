import MatrixGames.AuxiliaryRowEnergyLimit
import MatrixGames.GordonMatrixProcesses

namespace GameUniqueness.AuxiliaryRowEnergy
open MeasureTheory ProbabilityTheory Real Residual GaussianCopy Set Filter Finset
open scoped BigOperators NNReal Topology

variable {R C : Type*} [Fintype R] [Fintype C]

noncomputable def mixedLaw (μ : Measure ℝ) {J : Type*} : Option J → Measure ℝ
  | none => γ
  | some _ => μ

instance mixedProbability (μ : Measure ℝ) [IsProbabilityMeasure μ] {J : Type*} (j : Option J) :
    IsProbabilityMeasure (mixedLaw μ j) := by cases j <;> dsimp [mixedLaw,γ] <;> infer_instance

def pack {J : Type*} (z : ℝ) (w : J → ℝ) : Option J → ℝ
  | none => z
  | some i => w i

theorem length_sq {J : Type*} [Fintype J] (w : J → ℝ) : (length₂ w)^2=energy w :=
  sq_sqrt (sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (w j)))

theorem heavy_unit [DecidableEq C] (H : Finset C) (x : C → ℝ) (hu : energy x=1) :
    energy (pack (length₂ (fun j : ↥Hᶜ => x j)) (fun j : H => x j)) = 1 := by
  unfold energy
  rw [Fintype.sum_option]
  change (length₂ (fun j : ↥Hᶜ => x j))^2 + (∑ j : H, x j ^ 2) = _
  rw [length_sq]
  unfold energy
  rw [←Finset.sum_subtype H (fun _ => Iff.rfl) (fun j => x j^2),
    ←Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun j => x j^2),Finset.sum_compl_add_sum]
  exact hu

theorem pack_score {J : Type*} [Fintype J] (g r : ℝ) (a x : J → ℝ) :
    dot (pack g a) (pack r x) = r*g + ∑ j, a j*x j := by
  simp [dot,Fintype.sum_option,pack,mul_comm]

theorem curry_board (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : R×C → ℝ => fun i j => z (i,j)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => Measure.pi fun _ => μ) := by
  let e : (R → C → ℝ) ≃ᵐ (R×C → ℝ) := {
    toFun := fun z ij => z ij.1 ij.2
    invFun := fun z i j => z (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    measurable_toFun := measurable_pi_iff.mpr fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j) }
  suffices h : MeasurePreserving e (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => μ) from h.symm
  refine ⟨e.measurable,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have eqn : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left]
    exact ⟨fun h i j => h (i,j),fun h ⟨i,j⟩ => h i j⟩
  rw [eqn]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]

/-- Record actual independent heavy cells and the row Gaussian of Gordon's
auxiliary process as one iid family of mixed rows. -/
theorem mixed_board (μ : Measure ℝ) [IsProbabilityMeasure μ] (R C K : Type*)
    [Fintype R] [Fintype C] [Fintype K] :
    MeasurePreserving (fun z : (R×C → ℝ) × (R ⊕ K → ℝ) =>
      fun i => pack (z.2 (.inl i)) (fun j => z.1 (i,j)))
      ((Measure.pi fun _ => μ).prod (board _))
      (Measure.pi fun _ : R => Measure.pi (mixedLaw (J := C) μ)) := by
  let m := mixedLaw (J := C) μ
  have gaussianRow : MeasurePreserving (fun z : R ⊕ K → ℝ => fun i : R => z (.inl i))
      (board _) (board R) := by
    have f : MeasurePreserving Prod.fst ((board R).prod (board K)) (board R) := ⟨measurable_fst,by simp⟩
    exact f.comp (measurePreserving_sumPiEquivProdPi (fun _ : R ⊕ K => γ))
  have start := (curry_board (R := R) (C := C) μ).prod gaussianRow
  have zip := (measurePreserving_arrowProdEquivProdArrow (C → ℝ) ℝ R (fun _ => Measure.pi fun _ => μ) (fun _ => γ)).symm
  have one : MeasurePreserving (fun z : (C → ℝ) × ℝ => pack z.2 z.1)
      ((Measure.pi fun _ => μ).prod γ) (Measure.pi m) := by
    let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option C => ℝ)).symm
    have pe : MeasurePreserving e ((Measure.pi fun _ => μ).prod γ) (Measure.pi m) :=
      ⟨e.measurable,Measure.pi_map_piOptionEquivProd m⟩
    convert pe using 1
    funext z j; cases j <;> rfl
  exact (measurePreserving_pi (fun _ : R => (Measure.pi fun _ : C => μ).prod γ)
    (fun _ => Measure.pi m) (fun _ => one)).comp (zip.comp start)

private theorem std_sg : HasSubgaussianMGF id 1 γ := by
  have mf (t : ℝ) : mgf id γ t = exp (t^2/2) := by
    simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul] using
      (mgf_gaussianReal (μ := 0) (v := 1) (X := id) (Measure.map_id (μ := γ)) t)
  exact ⟨fun t => Integrable.of_integral_ne_zero ((mf t).trans_ne (exp_ne_zero _)),
    fun t => by simp [mf]⟩

private theorem sg_mono {b d : ℝ≥0} {μ : Measure ℝ} (sg : HasSubgaussianMGF id b μ) (h : b≤d) :
    HasSubgaussianMGF id d μ :=
  ⟨sg.integrable_exp_mul,fun t => (sg.mgf_le t).trans (exp_le_exp.mpr (by gcongr))⟩

/-- On the exact product law appearing in the Gordon comparison, all choices
of the optimizer give enough row energy simultaneously. -/
theorem heavy_length (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ≥0}
    (sym : MeasurePreserving (fun t : ℝ => -t) μ μ) (L : MemLp id 2 μ) (cent : ∫ x : ℝ, x ∂μ=0)
    (var : ∫ x : ℝ, x^2 ∂μ=1) (sg : HasSubgaussianMGF id b μ) {t : ℝ}
    (ht : 0≤t) (ht' : t<sqrt (1/2)) :
    ∃ D c : ℝ, 0<D ∧ 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Fin n),
      (H.card:ℝ) ≤ (n:ℝ)^(4/5:ℝ) →
      ((Measure.pi fun _ : Fin n × ↥H => μ).prod (board (Fin n ⊕ ↥Hᶜ))).real
      {z | ∃ x : Fin n → ℝ, energy x=1 ∧
        length₂ (fun i => Shape.clip D (length₂ (fun j : ↥Hᶜ => x j)*z.2 (.inl i) +
          ∑ j : H, z.1 (i,j)*x j)) ≤ t*sqrt n} ≤ exp (-(n:ℝ)*c)+2/n := by
  have hq : t^2<1/2 := by nlinarith [sq_lt_sq' (by linarith [sqrt_pos.2 (show (0:ℝ)<1/2 by norm_num)] : -sqrt (1/2)<t) ht',sq_sqrt (show (0:ℝ)≤1/2 by norm_num)]
  obtain ⟨D,c,hd,hc,E⟩ := eventual_energy (max 1 b) hq
  refine ⟨D,c,hd,hc,?_⟩
  filter_upwards [E] with n en
  intro H card
  let ν := mixedLaw (J := ↥H) μ
  have hh := en (Option ↥H) (by simpa using add_le_add_right card 1) ν
    (fun j => by cases j with | none => exact GaussianBridge.gaussian_neg | some _ => exact sym)
    (fun j => by cases j with | none => exact Gordon.gamma_three.mono_exponent (by norm_num) | some _ => exact L)
    (fun j => by cases j with | none => exact Gordon.gamma_zero | some _ => exact cent)
    (fun j => by cases j with | none => exact GaussianBridge.gaussian_second.2 | some _ => exact var)
    (fun j => by cases j with | none => exact sg_mono std_sg (le_max_left _ _) | some _ => exact sg_mono sg (le_max_right _ _))
  let E := {A : Fin n → Option ↥H → ℝ | ∃ w, energy w=1 ∧
    energy (fun i => Shape.clip D (dot (A i) w)) ≤ n*t^2}
  let f := fun z : (Fin n × ↥H → ℝ) × (Fin n ⊕ ↥Hᶜ → ℝ) =>
    fun i => pack (z.2 (.inl i)) (fun j => z.1 (i,j))
  let P := (Measure.pi fun _ : Fin n × ↥H => μ).prod (board (Fin n ⊕ ↥Hᶜ))
  letI : IsProbabilityMeasure P := ⟨by
    dsimp only [P]
    rw [←Set.univ_prod_univ,Measure.prod_prod]
    simp [Measure.pi_univ,board]⟩
  letI : IsProbabilityMeasure (Measure.pi fun _ : Fin n => Measure.pi (mixedLaw (J := ↥H) μ)) :=
    ⟨by simp [Measure.pi_univ]⟩
  have mp := mixed_board μ (Fin n) ↥H ↥Hᶜ
  have le := Measure.le_map_apply (μ := P) (f := f) mp.measurable.aemeasurable E
  rw [mp.map_eq] at le
  apply (measureReal_mono (μ := P) (s₂ := f ⁻¹' E) ?_).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) le).trans hh)
  rintro z ⟨x,hx,l⟩
  refine ⟨_,heavy_unit H x hx,?_⟩
  have sqh := pow_le_pow_left₀ (sqrt_nonneg _) l 2
  change (length₂ _)^2 ≤ _ at sqh
  rw [length_sq,mul_pow,sq_sqrt (Nat.cast_nonneg n),mul_comm] at sqh
  change energy (fun i => Shape.clip D (dot (f z i) _)) ≤ _
  simpa only [f,pack_score] using sqh
end GameUniqueness.AuxiliaryRowEnergy
