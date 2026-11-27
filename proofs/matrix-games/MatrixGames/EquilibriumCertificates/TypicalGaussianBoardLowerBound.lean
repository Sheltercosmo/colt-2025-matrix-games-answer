import MatrixGames.EquilibriumCertificates.GaussianCapTransfer
import MatrixGames.EquilibriumCertificates.GaussianBoardEnergy
import MatrixGames.EquilibriumCertificates.GaussianRowSpacing

/-! # The logarithmic cost of discovery on a typical Gaussian board

A globally correct rule receives only its private seed and the queried
Gaussian payoff observations. At fixed confidence, almost every board
requires conditional expected query count of order at least
$n\eta^2\log(n)/\epsilon_n^2$. The prior sample is independent of all
feedback and the rule may be chosen arbitrarily at each dimension. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set Real Filter Finset
open MatrixGames.EquilibriumCertificates NormalProjection
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem row_payoffs_eq (b η : ℝ) (θ : Cell n n→ℝ) (q : Fin n→ℝ) (hq : IsStrategy q) (i : Fin n) :
    rowPay (scaleBoard η (shiftedBoard (fun _ _ => b) id θ)) q i = η*((∑j,q j*θ (i,j))+b) := by
  rw [rowPay_scale]
  congr 1
  unfold rowPay shiftedBoard
  simp only [id_eq,add_mul,sum_add_distrib,←mul_sum,hq.2,mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

private theorem security_excludes_separation (b : ℝ) {η ε g : ℝ} (hp : 0<η) (gp : 0≤g)
    (gap : 4*ε<η*g) (q : Fin n→ℝ) (hq : IsStrategy q) (I : Finset (Fin n))
    (few : 256*(Finset.univ\I).card≤n) (θ : Cell n n→ℝ) (diff : θ∉concentrated n)
    (security : ∀ i,rowPay (scaleBoard η (shiftedBoard (fun _ _ => b) id θ)) q i ≤
      Selector.v (scaleBoard η (shiftedBoard (fun _ _ => b) id θ))+2*ε) :
    ¬RowSpacing.Separated I (n/256+n/256) g (fun i => (∑j,q j*θ (i,j))+b) := by
  intro sep
  let p := Selector.p (boardOf θ)
  let y := fun i => (∑j,q j*θ (i,j))+b
  let A := scaleBoard η (shiftedBoard (fun (_:Fin n) (_:Fin n) => b) id θ)
  have witness := affine_row_witness θ b hp
  have ec : (n:ℝ)*(∑i,(p i)^2)≤8 := le_of_not_gt diff
  have hsize : (32:ℝ)*(((Finset.univ\I).card+(n/256+n/256):ℕ):ℝ) ≤ n := by
    exact_mod_cast (by omega : 32*((Finset.univ\I).card+(n/256+n/256))≤n)
  have x := mul_le_mul_of_nonneg_right hsize (sum_nonneg (s:=univ) fun i _ => sq_nonneg (p i))
  have energy : (((Finset.univ\I).card+(n/256+n/256):ℕ):ℝ)*(∑ i,(p i)^2)≤1/4 := by nlinarith only [x,ec]
  obtain ⟨j,hj⟩ := RowSpacing.diffuse_regret I _ gp y p witness.1.2 witness.1.1 energy sep
  have base : Selector.v A ≤ η*(∑i,p i*y i) := calc
    _ = ∑ l,Selector.v A*q l := by rw [←mul_sum,hq.2,mul_one]
    _ ≤ ∑ l,colPay A p l*q l := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (witness.2 l) (hq.1 l)
    _ = ∑ i,p i*rowPay A q i := (expectedPay_comm A p q).symm
    _ = η*(∑i,p i*y i) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _
      rw [row_payoffs_eq b η θ q hq i]; ring
  have upper := security j
  rw [row_payoffs_eq b η θ q hq j] at upper
  change η*y j≤Selector.v A+2*ε at upper
  have bound : η*(g/2)≤2*ε := calc
    _ ≤ η*(y j-∑ i,p i*y i) := mul_le_mul_of_nonneg_left hj hp.le
    _ = η*y j-η*(∑ i,p i*y i) := mul_sub ..
    _ ≤ η*y j-Selector.v A := sub_le_sub_left base _
    _ ≤ _ := by linarith only [upper]
  rw [←mul_div_assoc] at bound
  linarith only [gap,bound]

private theorem posterior_security_bound (P : Rule n n) (b : ℝ) (v : ℝ≥0) (vp : 0<v)
    (η ε : ℝ) (hp : 0<η) (ep : 0<ε) (f : Answer n n) (hf : IsStrategy f.1 ∧ IsStrategy f.2)
    (hn : 1<n) (accuracy : (n:ℝ)*ε^2≤η^2*(v:ℝ)*log n/16384)
    (spacing : ∀ (I : Finset (Fin n)) (M : Fin n→ℝ) (V : Fin n→ℝ≥0) (s : ℝ),
      0≤s → (∀ i∈I,s≤sqrt (V i)) → n/256≤I.card →
      (Measure.pi fun i => gaussianReal (M i) (V i)).real
        {y | ¬RowSpacing.Separated I (n/256+n/256) (s*RowSpacing.scale n) y}≤RowSpacing.failureBound n)
    (x : Past) :
    let t := gaussianCap n η ε
    let xs := gaussianRecord (scaledRule η P) (fun _ _ => b) id t x
    normalRecordPosterior v xs {θ | θ∉concentrated n ∧ secureReport P f t
      (scaleBoard η (shiftedBoard (fun _ _ => b) id θ)) ε (scalePast η x)} ≤
      ENNReal.ofReal (RowSpacing.failureBound n) := by
  let t := gaussianCap n η ε
  let xs := gaussianRecord (scaledRule η P) (fun _ _ => b) id t x
  let q := (validatedReport P f t (scalePast η x)).2
  have hq : IsStrategy q := (validatedReport_strategies P f hf t _).2
  let k := recordCount xs
  let I := retainedRows k t
  let V := fun i => weightedVariance q (fun j => channelPosteriorVariance v (k (i,j)))
  let M := fun i => (∑ j,q j*((channelPosteriorVariance v (k (i,j)):ℝ)*recordSum xs (i,j)))+b
  let s := minSigma n v t
  have sp : 0≤s := sqrt_nonneg _
  let g := s*RowSpacing.scale n
  have gp : 0≤g := mul_nonneg sp (div_nonneg (sqrt_nonneg _) (by norm_num))
  have large : 4*ε<η*g := by
    simpa only [g,RowSpacing.scale,mul_assoc,s,t] using cap_separation hp ep vp hn accuracy
  have few : 256*(Finset.univ\I).card≤n := retained_card k t (record_count_at_cap _ _ _ _)
  have many : n/256≤I.card := by
    have eq := card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simp only [card_univ,Fintype.card_fin] at eq
    omega
  have high (i : Fin n) (hi : i∈I) : s≤sqrt (V i) :=
    sqrt_le_sqrt (row_variance_on_retained k t vp q hq.2 i hi)
  let bad := {y : Fin n→ℝ | ¬RowSpacing.Separated I (n/256+n/256) g y}
  have mb : MeasurableSet bad := (RowSpacing.measurableSet_separated I _ g).compl
  let y := fun (θ : Cell n n→ℝ) i => (∑ j,q j*θ (i,j))+b
  have mp : MeasurePreserving y (normalRecordPosterior v xs) (Measure.pi fun i => gaussianReal (M i) (V i)) :=
    record_row_law v xs q (fun _ => b)
  apply le_trans (measure_mono (t:=y ⁻¹' bad) ?_)
  · rw [mp.measure_preimage mb.nullMeasurableSet]
    have ek := ENNReal.ofReal_le_ofReal (spacing I M V s sp high many)
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),bad,g] using ek
  · rintro θ ⟨diff,sec⟩
    exact security_excludes_separation b hp gp large q hq I few θ diff sec

/-- For an arbitrary sequence of globally correct rules, the probability of a
board on which its conditional expected cost is smaller than an absolute
constant times the Gaussian discovery budget tends to zero. Here the board
is parameterized by a centered Gaussian field θ of variance v, and its physical
entries are η(b+θ). The feedback has variance η². -/
theorem typical_gaussian_lower_normalized (b : ℝ) (v : ℝ≥0) (vp : 0<v) (η δ : ℝ)
    (hp : 0<η) (small : δ≤1/10) (ε : ℕ→ℝ) (ep : ∀ n,0<ε n)
    (rate : Tendsto (fun n : ℕ => ε n*sqrt n) atTop (𝓝 0))
    (P : ∀ n, Rule (n+1) (n+1))
    (correct : ∀ n, globallyCorrect (P n) (BlockContrast.sqNN η*1) (ε (n+1)) δ) :
    Tendsto (fun n : ℕ => let N := n+1
      (Measure.pi fun _ : Cell N N => gaussianReal 0 v).real {θ |
        expected (P n) (scaledCells η (gaussianCells (shiftedBoard (fun _ _ => b) id θ))) <
          ENNReal.ofReal (gaussianBudget N η (ε N)/536870912)}) atTop (𝓝 0) := by
  have fb : Tendsto (fun n : ℕ => RowSpacing.failureBound (n+1)) atTop (𝓝 0) :=
    RowSpacing.failureBound_tendsto.comp (tendsto_add_atTop_nat 1)
  have tail := (concentrated_probability_tendsto v vp).add fb
  have limit := (tail.const_mul 4)
  simp only [add_zero,mul_zero] at limit
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ (by
    simpa only [Function.comp_def] using limit)
  have shift := tendsto_add_atTop_nat 1
  filter_upwards [shift.eventually (eventual_cap_conditions η hp v vp ε ep rate),
    shift.eventually RowSpacing.gaussian_spacing_eventually] with n cond spacing
  let N := n+1
  let t := gaussianCap N η (ε N)
  let μ := Measure.pi fun _ : Cell N N => gaussianReal 0 v
  let f : Answer N N := (Selector.p (fun (_:Fin N) (_:Fin N) => 0), Selector.q (fun (_:Fin N) (_:Fin N) => 0))
  have o := Selector.optimal (fun (_:Fin N) (_:Fin N) => (0:ℝ))
  have post := posterior_security_bound (P n) b v vp η (ε N) hp (ep N) f ⟨o.1.1,o.2.1⟩ cond.1 cond.2.1 spacing
  have lift := gaussian_cap_posterior_cost (P n) (fun _ _ => b) id η (ε N) δ v vp.ne' small (correct n)
    f t (concentrated N) (concentrated_measurable N) (ENNReal.ofReal (RowSpacing.failureBound N)) post
  let E := {θ : Cell N N→ℝ | expected (P n) (scaledCells η (gaussianCells (shiftedBoard (fun _ _ => b) id θ))) <
    ENNReal.ofReal ((t:ℝ)/2)}
  have realLift := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) lift
  have nonneg : 0≤RowSpacing.failureBound N := by unfold RowSpacing.failureBound; positivity
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/4),
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal nonneg] at realLift
  have er : μ.real E ≤ 4*(μ.real (concentrated N)+RowSpacing.failureBound N) := by
    change (1/4:ℝ)*μ.real E≤μ.real (concentrated N)+RowSpacing.failureBound N at realLift
    linarith
  apply le_trans _ er
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro θ cheap
  exact lt_of_lt_of_le cheap (ENNReal.ofReal_le_ofReal cond.2.2)

private def transportCells {a b : ℕ} {A B : Fin a→Fin b→ℝ} {c : ℝ≥0}
    (eq : A=B) (E : CellLaws A c) : CellLaws B c := eq ▸ E

private theorem transport_marginal {a b : ℕ} {A B : Fin a→Fin b→ℝ} {c : ℝ≥0}
    (eq : A=B) (E : CellLaws A c) (i : Cell a b) :
    (transportCells eq E).marginal i=E.marginal i := by cases eq; rfl

private def changeProxy {a b : ℕ} {B : Fin a→Fin b→ℝ} {u w : ℝ≥0} (eq : u=w) (E : CellLaws B u) :
    CellLaws B w where
  marginal := E.marginal
  probability := E.probability
  mean := E.mean
  proxy := eq ▸ E.proxy

/-- Independent Gaussian feedback with the displayed physical board as its
mean and variance η² at each cell. -/
def physicalGaussianCells {a b : ℕ} (A : Fin a→Fin b→ℝ) (η : ℝ) (hp : 0<η) :
    CellLaws A (BlockContrast.sqNN η) :=
  transportCells (by ext i j; change η*(A i j/η)=_; field_simp)
    (changeProxy (mul_one (BlockContrast.sqNN η)) (scaledCells η (gaussianCells (fun i j => A i j/η))))

theorem physicalGaussianCells_marginal {a b : ℕ} (A : Fin a→Fin b→ℝ) (η : ℝ) (hp : 0<η)
    (i : Cell a b) : (physicalGaussianCells A η hp).marginal i=gaussianReal (A i.1 i.2) (BlockContrast.sqNN η) := by
  unfold physicalGaussianCells
  rw [transport_marginal]
  change (scaledCells η (gaussianCells (fun i j => A i j/η))).marginal i=_
  rw [scaled_gaussian_marginal]
  congr 1
  field_simp

private theorem scaled_physical_count {a b : ℕ} (P : Rule a b) (A : Fin a→Fin b→ℝ) {η : ℝ}
    (hp : 0<η) :
    expected P (physicalGaussianCells (scaleBoard η A) η hp) = expected P (scaledCells η (gaussianCells A)) := by
  have h : law (physicalGaussianCells (scaleBoard η A) η hp)=law (scaledCells η (gaussianCells A)) := by
    unfold law
    congr 1
    funext i
    cases i with
    | none => rfl
    | some p =>
      change (physicalGaussianCells (scaleBoard η A) η hp).marginal p.2=(scaledCells η (gaussianCells A)).marginal p.2
      rw [physicalGaussianCells_marginal,scaled_gaussian_marginal]
      rfl
  unfold expected
  rw [h]

def physicalCoordinates (n : ℕ) (b η : ℝ) (hp : 0<η) : (Cell n n→ℝ) ≃ᵐ (Cell n n→ℝ) where
  toFun z := fun i => η*(b+z i)
  invFun z := fun i => z i/η-b
  left_inv z := by funext i; field_simp
  right_inv z := by funext i; field_simp; ring
  measurable_toFun := by change Measurable (fun z : Cell n n→ℝ => fun i => η*(b+z i)); fun_prop
  measurable_invFun := by change Measurable (fun z : Cell n n→ℝ => fun i => z i/η-b); fun_prop

theorem gaussian_physical_coordinates (n : ℕ) (μ σ η : ℝ) (hp : 0<η) :
    MeasurePreserving (physicalCoordinates n (μ/η) η hp)
      (Measure.pi fun _ : Cell n n => gaussianReal 0 (BlockContrast.sqNN (σ/η)))
      (Measure.pi fun _ : Cell n n => gaussianReal μ (BlockContrast.sqNN σ)) := by
  let v := BlockContrast.sqNN (σ/η)
  have H : MeasurePreserving (fun x : ℝ => x+μ/η) (gaussianReal 0 v) (gaussianReal (μ/η) v) :=
    ⟨by fun_prop,by simpa using gaussianReal_map_add_const (μ:=0) (v:=v) (μ/η)⟩
  have K : MeasurePreserving (fun x : ℝ => η*x) (gaussianReal (μ/η) v) (gaussianReal μ (BlockContrast.sqNN σ)) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,show η*(μ/η)=μ by field_simp]
    congr 1
    apply NNReal.eq
    change η^2*(σ/η)^2=σ^2
    field_simp
  apply measurePreserving_pi (f:=fun (_ : Cell n n) (x : ℝ) => η*(μ/η+x)) _ _
  intro _
  simpa [Function.comp_def,add_comm] using K.comp H

/-- The probability is over the original iid Gaussian payoff matrix in
physical units. The conditional expectation on each realized board is for
fresh Gaussian feedback of variance η². An arbitrary board-independent
sequence of globally correct adaptive rules is allowed. -/
theorem typical_gaussian_board_lower (μ σ η δ : ℝ) (sp : 0<σ) (hp : 0<η) (small : δ≤1/10)
    (ε : ℕ→ℝ) (ep : ∀ n,0<ε n)
    (rate : Tendsto (fun n : ℕ => ε n*sqrt n) atTop (𝓝 0))
    (P : ∀ n, Rule (n+1) (n+1))
    (correct : ∀ n, globallyCorrect (P n) (BlockContrast.sqNN η) (ε (n+1)) δ) :
    Tendsto (fun n : ℕ => let N := n+1
      (Measure.pi fun _ : Cell N N => gaussianReal μ (BlockContrast.sqNN σ)).real {A |
        expected (P n) (physicalGaussianCells (boardOf A) η hp) <
          ENNReal.ofReal (gaussianBudget N η (ε N)/536870912)}) atTop (𝓝 0) := by
  let v := BlockContrast.sqNN (σ/η)
  have vp : 0<v := by change 0<(σ/η)^2; positivity
  have target := typical_gaussian_lower_normalized (μ/η) v vp η δ hp small ε ep rate P
    (by simpa using correct)
  apply target.congr'
  apply Eventually.of_forall
  intro n
  let N := n+1
  let T := physicalCoordinates N (μ/η) η hp
  let S := {A : Cell N N→ℝ | expected (P n) (physicalGaussianCells (boardOf A) η hp) <
    ENNReal.ofReal (gaussianBudget N η (ε N)/536870912)}
  have mp := gaussian_physical_coordinates N μ σ η hp
  change _ = (Measure.pi fun _ : Cell N N => gaussianReal μ (BlockContrast.sqNN σ)).real S
  rw [measureReal_def,←mp.map_eq,T.measurableEmbedding.map_apply]
  apply congrArg ENNReal.toReal
  apply congrArg _
  ext θ
  change _ ↔ expected (P n) (physicalGaussianCells
    (scaleBoard η (shiftedBoard (fun _ _ => μ/η) id θ)) η hp)<_
  rw [scaled_physical_count]
  rfl

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
