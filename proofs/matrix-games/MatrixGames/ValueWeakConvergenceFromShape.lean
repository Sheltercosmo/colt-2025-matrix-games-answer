import MatrixGames.ValueDistributionFromShape
import MatrixGames.ValueMomentsFromTypicalTails

namespace GameUniqueness.ValueFromShape
open MeasureTheory Filter ProbabilityTheory Set ActualDeletion ActualSupport
open scoped NNReal ENNReal Topology

/-- Pointwise convergence of all real distribution functions gives weak
convergence. Finite unions of half-open intervals approximate each open set. -/
theorem weak_of_cdf (P : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (cdf : ∀ y : ℝ, Tendsto (fun n => (P n : Measure ℝ).real (Iic y)) atTop
      (𝓝 ((Q : Measure ℝ).real (Iic y)))) : Tendsto P atTop (𝓝 Q) := by
  classical
  let conv (s : Set ℝ) :=
    Tendsto (fun n => (P n : Measure ℝ).real s) atTop (𝓝 ((Q : Measure ℝ).real s))
  have intv (a b : ℝ) : conv (Ioc a b) := by
    by_cases hab : a≤b
    · have eqn (R : ProbabilityMeasure ℝ) : (R : Measure ℝ).real (Ioc a b) =
          (R : Measure ℝ).real (Iic b) - (R : Measure ℝ).real (Iic a) := by
        rw [←Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr hab) measurableSet_Iic]
      simpa only [conv,eqn] using (cdf b).sub (cdf a)
    · simp [conv,Ioc_eq_empty (fun h => hab h.le)]
  have combined (s t : Set ℝ) (ht : MeasurableSet t)
      (cs : conv s) (ct : conv t) (ci : conv (s∩t)) : conv (s∪t) := by
    have eqn (R : ProbabilityMeasure ℝ) : (R : Measure ℝ).real (s∪t) =
        (R : Measure ℝ).real s + (R : Measure ℝ).real t - (R : Measure ℝ).real (s∩t) :=
      eq_sub_of_add_eq (measureReal_union_add_inter ht)
    simpa only [conv,eqn] using (cs.add ct).sub ci
  have finite {ι : Type} (F : Finset ι) (a b : ι → ℝ) : conv (⋃ j∈F, Ioc (a j) (b j)) := by
    induction F using Finset.induction_on generalizing a b with
    | empty => simp [conv]
    | @insert j F hj ih =>
      rw [Finset.set_biUnion_insert,union_comm]
      apply combined _ _ measurableSet_Ioc (ih a b) (intv _ _)
      simp only [iUnion_inter,Ioc_inter_Ioc]
      exact ih _ _
  apply tendsto_of_forall_isOpen_le_liminf
  intro G ho
  let ι := {j : ℚ×ℚ // Ioc (j.1:ℝ) j.2 ⊆ G}
  let B (F : Finset ι) := ⋃ j∈F, Ioc (j.1.1:ℝ) j.1.2
  have sub (F) : B F ⊆ G := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hx
    exact j.property hj
  have eqn : (⋃ F, B F) = G := by
    apply Set.Subset.antisymm (iUnion_subset sub)
    intro x hx
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨r,har,hr⟩ := exists_rat_btwn ha
    obtain ⟨t,ht,htb⟩ := exists_rat_btwn hb
    let j : ι := ⟨(r,t),fun _ h => hs ⟨har.trans h.1,h.2.trans_lt htb⟩⟩
    exact mem_iUnion.mpr ⟨{j},mem_iUnion₂.mpr ⟨j,Finset.mem_singleton_self _,hr,ht.le⟩⟩
  have mono : Monotone B := fun _ _ h _ hx => by
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j,h hj,hm⟩
  have lim := tendsto_measure_iUnion_atTop (μ := (Q:Measure ℝ)) mono
  rw [eqn] at lim
  apply le_of_tendsto ((ENNReal.tendsto_toNNReal (measure_ne_top (Q:Measure ℝ) G)).comp lim)
  apply Eventually.of_forall
  intro F
  have cv : Tendsto (fun n => P n (B F)) atTop (𝓝 (Q (B F))) :=
    NNReal.tendsto_coe.mp (finite F _ _)
  change Q (B F) ≤ _
  rw [←cv.liminf_eq]
  apply liminf_le_liminf (.of_forall fun n => ?_) (hv :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨1,eventually_map.mpr
      (.of_forall fun n => ProbabilityMeasure.apply_le_one (P n) G)⟩)
  exact ENNReal.toNNReal_mono (measure_ne_top _ _) (measure_mono (sub F))

theorem flat_scaled_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (y : ℝ) :
    (valueLaw μ 0 1 n : Measure ℝ).real (Iic y) =
      (law μ (n+1) (n+1)).real {z | ScoreInversion.scaledValue z ≤ y} := by
  let N := n+1
  let e := fun (b : Fin N → Fin N → ℝ) (z : Fin N×Fin N) => b z.2 z.1
  have pres : MeasurePreserving e (iidColumns μ N) (law μ N N) :=
    (iidColumns_flatten μ N).comp (iidColumns_transpose μ N)
  have eqn (b : Fin N → Fin N → ℝ) :
      ScoreInversion.scaledValue (e b) = (N:ℝ)*boardValue (Nat.succ_pos n) b := by
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec (Nat.succ_pos n) b
    unfold ScoreInversion.scaledValue
    congr 1
    exact saddle_value_unique (Selector.optimal (readBoard (e b))).1
      (Selector.optimal (readBoard (e b))).2 hp hq
  let E := {z : Flat N N | ScoreInversion.scaledValue z ≤ y}
  have hm : MeasurableSet E := by
    apply measurableSet_le _ measurable_const
    exact measurable_const.mul (Selector.measurable_v.comp (by unfold readBoard; fun_prop))
  simp only [valueLaw,ProbabilityMeasure.toMeasure_map,Measure.real,sub_zero,div_one]
  rw [Measure.map_apply (measurable_const.mul (measurable_boardValue (Nat.succ_pos n))) measurableSet_Iic]
  change _ = ((law μ N N) E).toReal
  rw [←pres.measure_preimage hm.nullMeasurableSet]
  congr 2
  ext b
  change ((N:ℝ)*boardValue (Nat.succ_pos n) b ≤ y) ↔ ScoreInversion.scaledValue (e b) ≤ y
  rw [eqn]

/-- The exact weak-convergence premise used by GoodTails, for standardized
cell second moment one. -/
theorem weak_value_of_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x : ℝ, x^2 ∂μ)=1)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : ShapeInProbability μ) :
    Tendsto (valueLaw μ 0 1) atTop (𝓝 targetValueLaw) := by
  apply weak_of_cdf
  intro y
  have hpos : 0 < ∫ x : ℝ, x^2 ∂μ := by rw [unit]; norm_num
  have H := value_gaussian_cdf μ sym h₂ hpos hd shape y
  simp_rw [flat_scaled_cdf]
  convert H using 3
  change (gaussianReal 0 1).map (fun x : ℝ => Real.pi/2*x) = _
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.coe_injective
  change (Real.pi/2)^2=Real.pi^2*(∫ x : ℝ, x^2 ∂μ)/4
  rw [unit]
  ring

/-- Shape and the typical-board tail estimate suffice for each fixed
absolute moment. The exceptional boards are controlled using only the
second moment of the entry distribution. -/
theorem fixed_moments_of_shape_and_tails (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x : ℝ, x^2 ∂μ)=1)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : ShapeInProbability μ)
    (E : (n : ℕ) → Set (Fin (n+1) → Fin (n+1) → ℝ)) (meas : ∀ n, MeasurableSet (E n))
    (C c K a : ℝ) (hc : 0<c) (hK : 0≤K) (ha : 0<a)
    (rare : ∀ᶠ n in atTop, (iidColumns μ (n+1)).real (E n) ≤ C*Real.exp (-c*(n+1)))
    (tail : ∀ᶠ n in atTop, ∀ t>0, (iidColumns μ (n+1)).real
      ((E n)ᶜ ∩ {b | t < |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b|}) ≤ K*Real.exp (-a*t^2)) :
    ∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
      ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b|^s ∂(iidColumns μ (n+1))) atTop
      (𝓝 ((Real.pi/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ))) :=
  iid_fixed_moments_of_weak_and_good_tails μ h₂ unit.le (weak_value_of_shape μ sym h₂ unit hd shape)
    E meas C c K a hc hK ha rare tail

end GameUniqueness.ValueFromShape
