import MatrixGames.EquilibriumCertificates.FinitePolicyCircuit
import MatrixGames.EquilibriumCertificates.AtomicObservationBins

/-! The rational input law and the finite output symbols of the ordered-ring program. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel ObservationBins UniformSmoothing RationalNoiseScreen
open MeasureTheory Set Finset
open scoped BigOperators ENNReal
variable {I J Y V : Type*} [Fintype I] [Encodable I] [Fintype Y] [Encodable Y]
variable {n m : ℕ}

/-- One index j selects a configuration of noise laws, one rational atom list per cell.
The retained integer bin labels may vary by cell. -/
structure Channels (I J Y : Type*) (n m : ℕ) where
  mass : J → Cell n m → I → ℚ
  atom : J → Cell n m → I → ℚ
  origin : Cell n m → ℚ
  label : Cell n m → Y → ℤ
  width : ℚ
  radius : ℚ

def Channels.Valid (D : Channels I J Y n m) := (∀ j c i,0≤D.mass j c i) ∧
  (∀ j c, ∑ i,D.mass j c i=1) ∧ (∀ c,Function.Injective (D.label c)) ∧ 0<D.width ∧ 0<D.radius

def overlap (lo hi r : ℚ) (z : Circuit V) : Circuit V :=
  .mul (cmax (difference (cmin (scalar hi) (.add z (scalar r))) (cmax (scalar lo) (difference z (scalar r)))) (scalar 0))
    (scalar ((2*r)⁻¹))

theorem eval_overlap (v : V→ℝ) (lo hi r : ℚ) (z : Circuit V) :
    (overlap lo hi r z).eval v = fraction lo hi (z.eval v) r := by
  simp [overlap,eval_cmax,eval_cmin,difference,Circuit.eval,fraction,div_eq_mul_inv,sub_eq_add_neg]

def symbolCircuit (D : Channels I J Y n m) (j : J) (c : Cell n m) (z : Circuit V) (y : Y) :=
  let l := D.origin c+D.width*(D.label c y:ℤ)
  let u := D.origin c+D.width*((D.label c y+1):ℤ)
  sumArray fun i => Circuit.mul (scalar (D.mass j c i))
    (overlap l u D.radius (.add z (scalar (D.atom j c i))))

def channelCircuit (D : Channels I J Y n m) (j : J) (c : Cell n m) (z : Circuit V) : Option Y → Circuit V
  | some y => symbolCircuit D j c z y
  | none => difference (scalar 1) (sumArray fun y => symbolCircuit D j c z y)

variable [MeasurableSpace Y] [MeasurableSingletonClass (Option Y)]
private noncomputable def keep (D : Channels I J Y n m) (c : Cell n m) : ℤ → Option Y := Function.partialInv (D.label c)

noncomputable def channelLaw (D : Channels I J Y n m) (j : J) (c : Cell n m) (z : ℝ) : Measure (Option Y) :=
  ((smoothedLaw (law (D.mass j c) (D.atom j c)) (fun x => z+x) (D.radius:ℝ)).map
    (index (D.origin c) D.width)).map (keep D c)

theorem channelLaw_probability (D : Channels I J Y n m) (good : D.Valid) (j : J) (c : Cell n m) (z : ℝ) :
    IsProbabilityMeasure (channelLaw D j c z) := by
  letI := law_probability (x:=D.atom j c) (good.1 j c) (good.2.1 j c)
  have rp : (0:ℝ)<D.radius := by exact_mod_cast good.2.2.2.2
  let μ := smoothedLaw (law (D.mass j c) (D.atom j c)) (fun x => z+x) (D.radius:ℝ)
  haveI : IsProbabilityMeasure μ := smoothed_probability (μ:=law (D.mass j c) (D.atom j c))
    (show Measurable (fun x : ℝ => z+x) from measurable_const.add measurable_id) rp
  letI : IsProbabilityMeasure (μ.map (index (D.origin c) D.width)) := isProbabilityMeasure_map (index_measurable _ _).aemeasurable
  exact isProbabilityMeasure_map (μ:=μ.map (index (D.origin c) D.width)) (measurable_of_countable (keep D c)).aemeasurable

theorem eval_channelCircuit (D : Channels I J Y n m) (good : D.Valid)
    (j : J) (c : Cell n m) (z : Circuit V) (v : V→ℝ) (o : Option Y) :
    (channelCircuit D j c z o).eval v = (channelLaw D j c (z.eval v)).real {o} := by
  classical
  let μ := channelLaw D j c (z.eval v)
  letI : IsProbabilityMeasure μ := channelLaw_probability D good j c _
  have rp : (0:ℝ)<D.radius := by exact_mod_cast good.2.2.2.2
  have wp : (0:ℝ)<D.width := by exact_mod_cast good.2.2.2.1
  have hs (y : Y) : (symbolCircuit D j c z y).eval v=μ.real {some y} := by
    have keep_eq : keep D c ⁻¹' {some y}={D.label c y} := by
      ext k
      exact (Function.partialInv_of_injective (good.2.2.1 c) y k).trans eq_comm
    change _ = (Measure.map (keep D c) _).real _
    rw [measureReal_def,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),keep_eq]
    have prob := atomic_symbol_probability (D.mass j c) (D.atom j c) (good.1 j c) (good.2.1 j c)
      (z.eval v) (D.origin c) wp rp (D.label c y)
    rw [←measureReal_def,prob]
    simp [symbolCircuit,eval_sumArray,Circuit.eval,eval_overlap,edge]
  cases o with
  | some y => exact hs y
  | none =>
    have sum : (∑ y : Option Y,μ.real {y})=1 := by
      simpa using sum_measureReal_singleton (μ:=μ) (s:=(Finset.univ : Finset (Option Y)))
    rw [Fintype.sum_option] at sum
    change (difference (scalar 1) (sumArray fun y => symbolCircuit D j c z y)).eval v=μ.real {none}
    simp only [difference,Circuit.eval,eval_sumArray,hs,eval_scalar,Rat.cast_one]
    linarith

end GameUniqueness.EquilibriumCertificates.OrderedRing
