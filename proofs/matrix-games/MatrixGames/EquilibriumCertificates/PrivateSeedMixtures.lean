import MatrixGames.EquilibriumCertificates.CellCoverageLowerBounds

/-! # Exact randomization between two rules using the private seed

A rule receives one uniform seed. Splitting its interval and rescaling each
piece produces the branch choice together with a fresh uniform seed for the
chosen rule. This identity holds jointly with the infinite observation tape.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

def affineSeed (b a z : ℝ) := b+a*z

theorem affine_seed_measure (b : ℝ) {a : ℝ} (ha : 0<a) :
    ENNReal.ofReal a • seedLaw.map (affineSeed b a) = volume.restrict (Ioc b (b+a)) := by
  have pre : affineSeed b a ⁻¹' Ioc b (b+a) = Ioc 0 1 := by
    ext z
    change (b<b+a*z ∧ b+a*z≤b+a) ↔ 0<z ∧ z≤1
    rw [lt_add_iff_pos_right,add_le_add_iff_left,mul_pos_iff_of_pos_left ha]
    conv_lhs => rhs; rhs; rw [←mul_one a]
    exact and_congr_right fun _ => mul_le_mul_iff_of_pos_left ha
  have mf : Measurable (affineSeed b a) := measurable_const.add (measurable_const.mul measurable_id)
  have mv : ENNReal.ofReal a • (volume : Measure ℝ).map (affineSeed b a) = volume := by
    rw [show affineSeed b a = (b+·) ∘ (a*·) from rfl,←Measure.map_map (by fun_prop) (by fun_prop),
      ←Measure.map_smul]
    rw [show ENNReal.ofReal a • (volume : Measure ℝ).map (a*·) = volume by
      simpa only [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne']
    exact MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self _
  change ENNReal.ofReal a • ((volume.restrict (Ioc 0 1)).map (affineSeed b a)) = _
  rw [←pre,←Measure.restrict_map mf measurableSet_Ioc,←Measure.restrict_smul,mv]

theorem seed_split {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ENNReal.ofReal r • seedLaw.map (affineSeed 0 r) +
      ENNReal.ofReal (1-r) • seedLaw.map (affineSeed r (1-r)) = seedLaw := by
  rw [affine_seed_measure _ hr,affine_seed_measure _ (sub_pos.mpr hr'),zero_add,
    show r+(1-r)=1 by ring,←Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hr.le hr'.le]

def seedTape (f : ℝ → ℝ) (ω : Tape n m) : Tape n m
  | none => f (ω none)
  | some i => ω (some i)

theorem measurable_seedTape {f : ℝ → ℝ} (hf : Measurable f) : Measurable (seedTape (n:=n) (m:=m) f) := by
  apply measurable_pi_lambda; intro i
  cases i with
  | none => exact hf.comp (measurable_pi_apply _)
  | some _ => exact measurable_pi_apply _

private def marginalSeed (E : CellLaws A c) (f : ℝ → ℝ) : Index n m → Measure ℝ
  | none => seedLaw.map f
  | some x => E.marginal x.2

private theorem seed_cylinder (E : CellLaws A c) (f : ℝ → ℝ) (hf : Measurable f)
    (S : Finset (Index n m)) (s : Index n m → Set ℝ) (ms : ∀ i∈S, MeasurableSet (s i)) :
    ((law E).map (seedTape f)) (pi (↑S) s) = ∏ i ∈ S, marginalSeed E f i (s i) := by
  let g : Index n m → ℝ → ℝ := fun i => match i with | none => f | some _ => id
  have mg (i : Index n m) : Measurable (g i) := by cases i <;> first | exact hf | exact measurable_id
  rw [Measure.map_apply (measurable_seedTape hf) (MeasurableSet.pi S.countable_toSet ms)]
  have eq : seedTape f ⁻¹' pi (↑S) s = pi (↑S) (fun i => g i ⁻¹' s i) := by
    ext ω
    simp only [mem_preimage,mem_pi]
    exact forall_congr' fun i => forall_congr' fun _ => by cases i <;> rfl
  rw [eq,law,Measure.infinitePi_pi _ (fun i hi => (ms i hi).preimage (mg i))]
  apply Finset.prod_congr rfl
  intro i hi
  cases i with
  | none => exact (Measure.map_apply hf (ms _ hi)).symm
  | some _ => rfl

theorem split_tape_law (E : CellLaws A c) {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ENNReal.ofReal r • (law E).map (seedTape (affineSeed 0 r)) +
    ENNReal.ofReal (1-r) • (law E).map (seedTape (affineSeed r (1-r))) = law E := by
  classical
  let f := affineSeed 0 r
  let g := affineSeed r (1-r)
  have mf : Measurable f := by unfold f affineSeed; fun_prop
  have mg : Measurable g := by unfold g affineSeed; fun_prop
  apply Measure.eq_infinitePi
  intro S s ms
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [seed_cylinder E _ mf S s ms,seed_cylinder E _ mg S s ms]
  let t := fun i => distribution E i (s i)
  have same (h : ℝ → ℝ) (U : Finset (Index n m)) (no : none∉U) :
      (∏ i ∈ U, marginalSeed E h i (s i)) = ∏ i ∈ U, t i := by
    apply Finset.prod_congr rfl
    intro i hi
    cases i with
    | none => exact (no hi).elim
    | some _ => rfl
  by_cases mem : none ∈ S
  · rw [←Finset.prod_erase_mul _ _ mem,←Finset.prod_erase_mul _ (fun i => marginalSeed E g i (s i)) mem,
      ←Finset.prod_erase_mul _ t mem,same _ _ (Finset.not_mem_erase _ _),
      same _ _ (Finset.not_mem_erase _ _)]
    have eq := congrArg (fun μ : Measure ℝ => μ (s none)) (seed_split hr hr')
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul] at eq
    change _ = _ * seedLaw (s none)
    rw [←eq,mul_add]
    ac_rfl
  · rw [same _ _ mem,same _ _ mem,←add_mul,←ENNReal.ofReal_add hr.le (sub_nonneg.mpr hr'.le),
      show r+(1-r)=1 by ring,ENNReal.ofReal_one,one_mul]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
