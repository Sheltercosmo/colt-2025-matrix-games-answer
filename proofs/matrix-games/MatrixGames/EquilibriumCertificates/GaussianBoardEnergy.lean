import MatrixGames.EquilibriumCertificates.GaussianCapGeometry
import MatrixGames.OptimalSimplexWeightShape

/-! # A diffuse saddle witness on the random physical board

The selector on the standardized board provides a measurable row witness
on every shifted and positively rescaled board. The probability of an
excessively concentrated witness tends to zero for every positive prior
variance. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Filter Finset Set
open MatrixGames.EquilibriumCertificates
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
variable {n : ℕ} [NeZero n]

def boardOf (θ : Cell n n→ℝ) := fun i j => θ (i,j)

def concentrated (n : ℕ) [NeZero n] : Set (Cell n n→ℝ) :=
  {θ | 8 < (n:ℝ)*∑ i, (Selector.p (boardOf θ) i)^2}

theorem concentrated_measurable (n : ℕ) [NeZero n] : MeasurableSet (concentrated n) := by
  have bm : Measurable (boardOf (n:=n)) := by unfold boardOf; fun_prop
  exact measurableSet_lt measurable_const (measurable_const.mul <|
    Finset.measurable_sum _ fun i _ => ((Selector.measurable_p.comp bm).eval (a:=i)).pow_const 2)

/-- Adding a common center and changing payoff units preserves a saddle
witness on its original action labels. -/
theorem affine_row_witness (θ : Cell n n→ℝ) (b : ℝ) {η : ℝ} (hp : 0<η) :
    let B := scaleBoard η (shiftedBoard (fun _ _ => b) id θ)
    RowOptimalAt B (Selector.v B) (Selector.p (boardOf θ)) := by
  let A := boardOf θ
  let B := scaleBoard η (shiftedBoard (fun (_:Fin n) (_:Fin n) => b) id θ)
  obtain ⟨r,c⟩ := Selector.optimal A
  have ca (j : Fin n) : colPay B (Selector.p A) j=η*(b+colPay A (Selector.p A) j) := by
    rw [colPay_scale]
    congr 1
    simp only [colPay,shiftedBoard, id_eq, mul_add, sum_add_distrib,←sum_mul,r.1.2,one_mul,A,boardOf]
  have ra (i : Fin n) : rowPay B (Selector.q A) i=η*(b+rowPay A (Selector.q A) i) := by
    rw [rowPay_scale]
    congr 1
    simp only [rowPay,shiftedBoard,id_eq,add_mul,sum_add_distrib,←mul_sum,c.1.2,mul_one,A,boardOf]
  have rr : RowOptimalAt B (η*(b+Selector.v A)) (Selector.p A) :=
    ⟨r.1,fun j => (mul_le_mul_of_nonneg_left (add_le_add_left (r.2 j) _) hp.le).trans_eq (ca j).symm⟩
  have cc : ColOptimalAt B (η*(b+Selector.v A)) (Selector.q A) :=
    ⟨c.1,fun i => (ra i).trans_le (mul_le_mul_of_nonneg_left (add_le_add_left (c.2 i) _) hp.le)⟩
  have eq := le_antisymm (weak_duality (Selector.optimal B).1 cc) (weak_duality rr (Selector.optimal B).2)
  change RowOptimalAt B (Selector.v B) (Selector.p A)
  rw [eq]
  exact rr

private theorem normal_centered (v : ℝ≥0) :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) := by
  refine ⟨measurable_neg,?_⟩
  simpa using (gaussianReal_map_const_mul (μ:=0) (v:=v) (-1))

private theorem normal_second (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) ∧
    (∫ x : ℝ,x^2 ∂gaussianReal 0 v)=v := by
  let s := sqrt (v:ℝ)
  have sq : s^2=v := sq_sqrt v.2
  have m : MeasurePreserving (fun x : ℝ => s*x) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal (0:ℝ)) (NNReal.eq sq)
  have g := GaussianBridge.gaussian_second
  have sm : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  refine ⟨(m.integrable_comp sm.aestronglyMeasurable).mp ?_,?_⟩
  · convert g.1.const_mul (s^2) using 1
    funext x; exact mul_pow s x 2
  · rw [←m.map_eq,integral_map m.measurable.aemeasurable sm.aestronglyMeasurable]
    simp_rw [mul_pow]
    rw [integral_const_mul,g.2,mul_one,sq]

/-- The diffuse witness fails on a vanishing set of original independent
Gaussian boards. The dimension n+1 is used to avoid an empty game. -/
theorem concentrated_probability_tendsto (v : ℝ≥0) (vp : 0<v) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Cell (n+1) (n+1) =>
      gaussianReal 0 v).real (concentrated (n+1))) atTop (𝓝 0) := by
  have moments := normal_second v
  have sq := sq_sqrt v.2
  obtain ⟨C,_,c,cp,tail⟩ := SimplexShape.all (gaussianReal 0 v) (normal_centered v)
    moments.1 (sqrt v) (sqrt_pos.mpr (by exact_mod_cast vp)) (moments.2.trans sq.symm) 1 zero_lt_one
  have rate : Tendsto (fun n : ℕ => C*exp (-c*(n+1:ℕ))) atTop (𝓝 0) := by
    have diverges : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have decay := tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr cp)).mpr diverges)
    simpa using decay.const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ rate
  filter_upwards [tail] with n h
  rw [Nat.cast_add_one]
  apply le_trans _ h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro θ bad
  refine ⟨Selector.p (boardOf θ),Or.inl (Selector.optimal (boardOf θ)).1,?_⟩
  intro good
  have up := (abs_lt.mp good.2).2
  change 8 < ((n+1:ℕ):ℝ)*(∑ i,(Selector.p (boardOf θ) i)^2) at bad
  change ((n+1:ℕ):ℝ)*(∑ i,(Selector.p (boardOf θ) i)^2)-π < 1 at up
  linarith [pi_lt_four]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
