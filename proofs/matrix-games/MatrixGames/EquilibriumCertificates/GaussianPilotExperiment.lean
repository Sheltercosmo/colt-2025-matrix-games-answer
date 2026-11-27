import MatrixGames.EquilibriumCertificates.TypicalGaussianBoardLowerBound
import MatrixGames.JointLimitFromStrategyShape
import MatrixGames.EquilibriumCertificates.EmpiricalSaddleValidation

/-! # Gaussian pilot observations and their posterior innovations

The pilot reads every cell equally often. Independent averaging produces a
Gaussian empirical board. An orthogonal transformation of two independent
standard Gaussian boards expresses the original board as an affine function
of the empirical board plus independent Gaussian residuals. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.GaussianPilot
open MeasureTheory ProbabilityTheory Real Filter Set
open PoissonBridge MatrixGames.EquilibriumCertificates.NormalProjection
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
variable {I : Type*} [Fintype I] {n : ℕ} [NeZero n]

def pilot (n k : ℕ) (ω : Tape n n) := fun ij : Cell n n =>
  empiricalBoard (offsetSample 0 k) ω ij.1 ij.2

def standard (I : Type*) [Fintype I] := Measure.pi fun _ : I => gaussianReal 0 1
instance standard_probability (I : Type*) [Fintype I] : IsProbabilityMeasure (standard I) := by
  unfold standard; infer_instance

def observationScale (η : ℝ) (k : ℕ) := η/sqrt k

omit [NeZero n] in
theorem pilot_measurable (k : ℕ) : Measurable (pilot n k) := by
  unfold pilot empiricalBoard
  apply measurable_pi_lambda
  intro i
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun u _ => measurable_pi_apply _

theorem affine_gaussian_board (a : I→ℝ) (σ : ℝ) :
    MeasurePreserving (fun x : I→ℝ => fun i => a i+σ*x i) (standard I)
      (Measure.pi fun i => gaussianReal (a i) (BlockContrast.sqNN σ)) := by
  have S : MeasurePreserving (fun y : ℝ => σ*y) (gaussianReal 0 1) (gaussianReal 0 (BlockContrast.sqNN σ)) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]; rfl
  apply measurePreserving_pi (fun _ : I => gaussianReal 0 1) (fun i => gaussianReal (a i) (BlockContrast.sqNN σ)) (f := fun i y => a i + σ*y)
  intro i
  have T : MeasurePreserving (fun y : ℝ => a i+y) (gaussianReal 0 (BlockContrast.sqNN σ))
      (gaussianReal (a i) (BlockContrast.sqNN σ)) :=
    ⟨by fun_prop,by simpa using gaussianReal_map_const_add (μ:=0) (v:=BlockContrast.sqNN σ) (a i)⟩
  exact T.comp S

omit [NeZero n] in
/-- Given a fixed board, all pilot sample means are independent Gaussians. -/
theorem physical_pilot_law (A : Cell n n→ℝ) (η : ℝ) (hp : 0<η) (k : ℕ) (hk : 0<k) :
    MeasurePreserving (pilot n k) (law (physicalGaussianCells (boardOf A) η hp))
      (Measure.pi fun i => gaussianReal (A i) (BlockContrast.sqNN (observationScale η k))) := by
  let E := physicalGaussianCells (boardOf A) η hp
  let ix : Cell n n × Fin k → Index n n := fun u => some (0+(slot k u.1 u.2:ℕ),u.1)
  let read := fun (ω : Tape n n) (u : Cell n n×Fin k) => ω (ix u)
  have inj : ix.Injective := by
    rintro ⟨a,u⟩ ⟨b,w⟩ h
    exact (Fintype.equivFin _).injective (Fin.ext (by simpa [ix,slot] using congrArg Prod.fst (Option.some.inj h)))
  have m (i) : Measurable (fun ω : Tape n n => read ω i) := measurable_pi_apply _
  have ind := (independent_coordinates E).precomp inj
  have eq := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (m i).aemeasurable)).mp ind
  have mr : MeasurePreserving read (law E) (Measure.pi fun i : Cell n n×Fin k =>
      gaussianReal (A i.1) (BlockContrast.sqNN η)) := by
    refine ⟨measurable_pi_lambda _ m,?_⟩
    change (law E).map read =_ at eq
    rw [eq]
    congr 1
    funext i
    change (law E).map (fun ω => ω (ix i))=_
    rw [marginal_map]
    exact physicalGaussianCells_marginal (boardOf A) η hp i.1
  let weight := fun _ : Fin k => 1/(k:ℝ)
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have each (i : Cell n n) := normal_projection (fun _ : Fin k => A i)
    (fun _ => BlockContrast.sqNN η) weight
  have av (i : Cell n n) : (∑ j : Fin k, weight j*A i)=A i := by simp [weight]; field_simp
  have vv : weightedVariance weight (fun _ => BlockContrast.sqNN η)=BlockContrast.sqNN (observationScale η k) := by
    apply NNReal.eq
    change (∑ _ : Fin k, η^2*(1/(k:ℝ))^2)=(η/sqrt k)^2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_pow η (sqrt k),sq_sqrt kp.le]
    field_simp; ring
  have row := measurePreserving_pi _ _ each
  simp only [av,vv] at row
  have chain := (row.comp (curry_cells fun ij : Cell n n×Fin k => gaussianReal (A ij.1) (BlockContrast.sqNN η))).comp mr
  convert chain using 1
  funext ω i
  change (∑ u : Fin k,read ω (i,u))/(k:ℝ)=∑ u,weight u*read ω (i,u)
  rw [←Finset.mul_sum]
  ring

def rotate (a d : ℝ) (z : ℝ×ℝ) := (a*z.1+d*z.2,d*z.1-a*z.2)

/-- Orthogonal two-channel Gaussian rotation, with arbitrary correlation. -/
theorem rotate_pair (a d : ℝ) (unit : a^2+d^2=1) :
    MeasurePreserving (rotate a d) (gaussianPair 1) (gaussianPair 1) := by
  have hm : Measurable (rotate a d) := by unfold rotate; fun_prop
  let P := (gaussianPair 1).map (rotate a d)
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_map hm.aemeasurable
  change MeasurePreserving (rotate a d) _ _
  refine ⟨hm,?_⟩
  have mg (r s : ℝ) : (∫ z,exp (r*z.1+s*z.2) ∂P)= ∫ z,exp (r*z.1+s*z.2) ∂gaussianPair 1 := by
    unfold P
    rw [integral_map hm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
    have eq (z : ℝ×ℝ) : r*(rotate a d z).1+s*(rotate a d z).2 =
      (r*a+s*d)*z.1+(r*d-s*a)*z.2 := by unfold rotate; ring
    simp_rw [eq]
    rw [gaussian_pair_laplace,gaussian_pair_laplace]
    congr 1
    have h : (r*a+s*d)^2+(r*d-s*a)^2=(r^2+s^2)*(a^2+d^2) := by ring
    rw [h,unit,mul_one]
  have ip (r s : ℝ) : Integrable (fun z : ℝ×ℝ => exp (r*z.1+s*z.2)) P :=
    Integrable.of_integral_ne_zero ((mg r s).trans_ne ((gaussian_pair_laplace 1 r s).trans_ne (exp_ne_zero _)))
  change P=gaussianPair 1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have cv := Curtiss.weak_of_laplace (fun _ => P) (gaussianPair 1) (fun _ => ip)
    (gaussian_pair_laplace_integrable _) (fun r s => (mg r s) ▸ tendsto_const_nhds) f
  exact tendsto_nhds_unique tendsto_const_nhds cv

def rotateBoards (a d : ℝ) (z : (I→ℝ)×(I→ℝ)) :=
  (fun i => a*z.1 i+d*z.2 i,fun i => d*z.1 i-a*z.2 i)

theorem rotate_boards (a d : ℝ) (unit : a^2+d^2=1) :
    MeasurePreserving (rotateBoards (I:=I) a d) ((standard I).prod (standard I))
      ((standard I).prod (standard I)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I
  have wrap : MeasurePreserving e (Measure.pi fun _ : I => gaussianPair 1) ((standard I).prod (standard I)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ I _ _
  have mid := measurePreserving_pi _ _ fun _ : I => rotate_pair a d unit
  exact (wrap.comp mid).comp wrap.symm

def physicalBoard (μ σ : ℝ) (X : I→ℝ) := fun i => μ + σ*X i

def actualBoard (μ σ a d : ℝ) (X Y : I→ℝ) :=
  fun i => μ+σ*a*X i+σ*d*Y i

private theorem integral_transport {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {p : Measure α} {q : Measure β} {f : α→β} (m : MeasurePreserving f p q)
    {g : β→ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ x,g (f x) ∂p) = ∫⁻ x,g x ∂q := by
  rw [←m.map_eq,lintegral_map mg m.measurable]

omit [NeZero n] in
theorem conditional_integral (A : Cell n n→ℝ) (η : ℝ) (hp : 0<η) (k : ℕ) (hk : 0<k)
    {g : (Cell n n→ℝ)→ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ ω,g (pilot n k ω) ∂law (physicalGaussianCells (boardOf A) η hp)) =
    ∫⁻ y,g (fun i => A i+observationScale η k*y i) ∂standard _ := by
  rw [integral_transport (physical_pilot_law A η hp k hk) mg,integral_transport (affine_gaussian_board A _) mg]

omit [NeZero n] in
/-- The exact joint law of the true board and the operational pilot mean,
written in terms of the standardized pilot and its independent innovations. -/
theorem posterior_integral (μ σ η : ℝ) (hs : 0<σ) (hp : 0<η) (k : ℕ) (hk : 0<k)
    {g : ((Cell n n→ℝ)×(Cell n n→ℝ))→ℝ≥0∞} (mg : Measurable g) :
    let d := observationScale η k
    let R := sqrt (σ^2+d^2)
    (∫⁻ A, ∫⁻ ω,g (A,pilot n k ω) ∂law (physicalGaussianCells (boardOf A) η hp)
      ∂Measure.pi (fun _ => gaussianReal μ (BlockContrast.sqNN σ))) =
    ∫⁻ X, ∫⁻ Y,g (actualBoard μ σ (σ/R) (d/R) X Y,physicalBoard μ R X)
      ∂standard _ ∂standard _ := by
  let d := observationScale η k
  let R := sqrt (σ^2+d^2)
  have rsp : 0<σ^2+d^2 := by positivity
  have rp : 0<R := sqrt_pos.mpr rsp
  have rs : R^2=σ^2+d^2 := sq_sqrt rsp.le
  have un : (σ/R)^2+(d/R)^2=1 := by field_simp; nlinarith
  let S := standard (Cell n n)
  let H := fun (A : Cell n n→ℝ) => ∫⁻ Y,g (A,fun i => A i+d*Y i) ∂S
  let F := fun (z : (Cell n n→ℝ)×(Cell n n→ℝ)) => g (z.1,fun i => z.1 i+d*z.2 i)
  have fm : Measurable F := by unfold F; apply mg.comp; fun_prop
  have hm : Measurable H := fm.lintegral_prod_right' (ν:=S)
  change (∫⁻ A, ∫⁻ ω,g (A,pilot n k ω) ∂law (physicalGaussianCells (boardOf A) η hp) ∂_) = _
  calc
    _ = ∫⁻ A,H A ∂Measure.pi (fun _ => gaussianReal μ (BlockContrast.sqNN σ)) :=
      lintegral_congr fun A => conditional_integral A η hp k hk (g:=fun B => g (A,B)) (mg.comp (measurable_const.prodMk measurable_id))
    _ = _ := ?_
  rw [←integral_transport (affine_gaussian_board (fun _ : Cell n n => μ) σ) hm]
  let J := fun (z : (Cell n n→ℝ)×(Cell n n→ℝ)) =>
    g (actualBoard μ σ (σ/R) (d/R) z.1 z.2,physicalBoard μ R z.1)
  have jm : Measurable J := by unfold J; apply mg.comp; unfold actualBoard physicalBoard; fun_prop
  have changeVar := integral_transport (rotate_boards (I:=Cell n n) (σ/R) (d/R) un) jm
  change (∫⁻ z,(J ∘ rotateBoards (σ/R) (d/R)) z ∂S.prod S) = ∫⁻ z,J z ∂S.prod S at changeVar
  rw [lintegral_prod _ (jm.comp (rotate_boards (σ/R) (d/R) un).measurable).aemeasurable,
      lintegral_prod _ jm.aemeasurable] at changeVar
  refine Eq.trans ?_ changeVar
  apply lintegral_congr; intro X
  apply lintegral_congr; intro Y
  apply congrArg g
  apply Prod.ext <;> funext i <;> dsimp [actualBoard,physicalBoard,rotateBoards]
  · field_simp; nlinarith [congrArg (fun t : ℝ => σ*X i*t) rs]
  · field_simp; ring

def selection (B : Cell n n→ℝ) : Answer n n :=
  (Selector.p (boardOf B),Selector.q (boardOf B))

def poor (ε : ℝ) : Set ((Cell n n→ℝ)×(Cell n n→ℝ)) :=
  {z | ¬Holdout.diffuse (selection z.2) ∨
    ∃ i j, ε/4 < rowPay (boardOf z.1) (selection z.2).2 i - colPay (boardOf z.1) (selection z.2).1 j}

omit [NeZero n] in
theorem selection_m : Measurable (selection (n:=n)) := by
  have b : Measurable (boardOf (n:=n)) := by unfold boardOf; fun_prop
  exact (Selector.measurable_p.comp b).prodMk (Selector.measurable_q.comp b)

omit [NeZero n] in
theorem poor_m (ε : ℝ) : MeasurableSet (poor (n:=n) ε) := by
  unfold poor
  rw [Set.setOf_or]
  apply MeasurableSet.union ((Holdout.diffuse_m.preimage (selection_m.comp measurable_snd)).compl)
  simp only [Set.setOf_exists]
  apply MeasurableSet.iUnion; intro i
  apply MeasurableSet.iUnion; intro j
  apply measurableSet_lt measurable_const
  have sel : Measurable (fun z : (Cell n n→ℝ)×(Cell n n→ℝ) => selection z.2) := selection_m.comp measurable_snd
  have p := sel.fst
  have q := sel.snd
  unfold rowPay colPay boardOf
  fun_prop

def indicator (ε : ℝ) := (poor (n:=n) ε).indicator (fun _ => (1:ℝ≥0∞))

omit [NeZero n] in
theorem indicator_m (ε : ℝ) : Measurable (indicator (n:=n) ε) := measurable_const.indicator (poor_m ε)

omit [NeZero n] in
theorem pilot_risk_integral (A : Cell n n→ℝ) (η : ℝ) (hp : 0<η) (k : ℕ) (ε : ℝ) :
    law (physicalGaussianCells (boardOf A) η hp) (Holdout.poorPilot (boardOf A) ε k) =
      ∫⁻ ω,indicator ε (A,pilot n k ω) ∂law (physicalGaussianCells (boardOf A) η hp) := by
  let f := fun ω => (A,pilot n k ω)
  have fm : Measurable f := measurable_const.prodMk (pilot_measurable k)
  change _ = ∫⁻ ω,(poor ε).indicator (fun _ => (1:ℝ≥0∞)) (f ω) ∂_
  rw [lintegral_indicator_const_comp fm (poor_m ε) 1,one_mul]
  rfl

omit [NeZero n] in
theorem pilot_risk_measurable (η : ℝ) (hp : 0<η) (k : ℕ) (hk : 0<k) (ε : ℝ) :
    Measurable (fun A : Cell n n→ℝ => law (physicalGaussianCells (boardOf A) η hp)
      (Holdout.poorPilot (boardOf A) ε k)) := by
  simp_rw [pilot_risk_integral _ η hp k ε]
  have eq (A : Cell n n→ℝ) := conditional_integral A η hp k hk
    (g:=fun B => indicator ε (A,B)) ((indicator_m ε).comp (measurable_const.prodMk measurable_id))
  simp_rw [eq]
  let f := fun z : (Cell n n→ℝ)×(Cell n n→ℝ) => indicator ε (z.1,fun i => z.1 i + observationScale η k * z.2 i)
  have m : Measurable f := by unfold f; apply (indicator_m ε).comp; fun_prop
  exact m.lintegral_prod_right'

omit [NeZero n] in
private theorem affine_col (A : Cell n n→ℝ) {p : Fin n→ℝ} (h : IsStrategy p) (μ r : ℝ) (j : Fin n) :
    colPay (boardOf (physicalBoard μ r A)) p j = μ+r*colPay (boardOf A) p j := by
  unfold physicalBoard boardOf colPay
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,h.2,one_mul]
  rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intros; ring

omit [NeZero n] in
private theorem affine_row (A : Cell n n→ℝ) {q : Fin n→ℝ} (h : IsStrategy q) (μ r : ℝ) (i : Fin n) :
    rowPay (boardOf (physicalBoard μ r A)) q i = μ+r*rowPay (boardOf A) q i := by
  unfold physicalBoard boardOf rowPay
  simp only [add_mul,Finset.sum_add_distrib,←Finset.mul_sum,h.2,mul_one,mul_assoc]

theorem selection_optimal (A : Cell n n→ℝ) (μ : ℝ) {r : ℝ} (hr : 0<r) :
    let x := selection (physicalBoard μ r A)
    RowOptimalAt (boardOf A) (Selector.v (boardOf A)) x.1 ∧ ColOptimalAt (boardOf A) (Selector.v (boardOf A)) x.2 := by
  let B := boardOf (physicalBoard μ r A)
  obtain ⟨pr,qr⟩ := Selector.optimal B
  let v := (Selector.v B-μ)/r
  have p : RowOptimalAt (boardOf A) v (Selector.p B) := by
    refine ⟨pr.1,fun j => (div_le_iff₀ hr).mpr ?_⟩
    have hh := pr.2 j
    change _ ≤ colPay (boardOf (physicalBoard μ r A)) _ _ at hh
    rw [affine_col _ pr.1] at hh
    linarith
  have q : ColOptimalAt (boardOf A) v (Selector.q B) := by
    refine ⟨qr.1,fun i => (le_div_iff₀ hr).mpr ?_⟩
    have hh := qr.2 i
    change rowPay (boardOf (physicalBoard μ r A)) _ _ ≤ _ at hh
    rw [affine_row _ qr.1] at hh
    linarith
  have e : v=Selector.v (boardOf A) := le_antisymm (weak_duality p (Selector.optimal _).2) (weak_duality (Selector.optimal _).1 q)
  exact e ▸ And.intro p q

/-- Every equilibrium of a positive affine transform of a standard Gaussian
board has diffuse strategies outside the same exceptional set, uniformly in its
center and scale. -/
theorem pilot_energy_bound : ∃ C>0, ∃ c>0, ∀ᶠ t : ℕ in atTop, ∀ μ r : ℝ, 0<r →
    (standard (Cell (t+1) (t+1))) {X | ¬Holdout.diffuse (selection (physicalBoard μ r X))} ≤
      ENNReal.ofReal (C*exp (-c*(t+1))) := by
  obtain ⟨C,Cp,c,cp,hi⟩ := SimplexShape.all (gaussianReal 0 1) GaussianBridge.gaussian_neg
    GaussianBridge.gaussian_second.1 1 zero_lt_one (by simpa using GaussianBridge.gaussian_second.2) 1 zero_lt_one
  refine ⟨C,Cp,c,cp,?_⟩
  filter_upwards [hi] with t H μ r rp
  have u : 0 < ((t+1:ℕ):ℝ) := by positivity
  rw [←MeasureTheory.ofReal_measureReal (μ:=standard (Cell (t+1) (t+1))) (s:={X | ¬Holdout.diffuse (selection (physicalBoard μ r X))})]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (measureReal_mono (μ:=standard (Cell (t+1) (t+1))) ?_) H
  intro X h
  let x := selection (physicalBoard μ r X)
  have opt := selection_optimal X μ rp
  change ¬((∑ i,(x.1 i)^2)≤8/(t+1:ℕ) ∧ (∑ j,(x.2 j)^2)≤8/(t+1:ℕ)) at h
  push_neg at h
  have fail (w : Fin (t+1)→ℝ) (gt : 8/((t+1:ℕ):ℝ) < ∑ i,(w i)^2) :
      ¬ (SimplexShape.close w 1 ∧ |(t+1:ℕ)*Residual.energy w-π|<1) := by
    intro good
    have large := (div_lt_iff₀ u).mp gt
    have small := (abs_lt.mp good.2).2
    change ((t+1:ℕ):ℝ)*(∑ i,(w i)^2)-π < 1 at small
    nlinarith [pi_lt_four]
  by_cases b : (∑ i,(x.1 i)^2)≤8/(t+1:ℕ)
  · exact ⟨x.2, Or.inr opt.2, fail _ (h b)⟩
  · exact ⟨x.1, Or.inl opt.1, fail _ (lt_of_not_ge b)⟩

/-- A one-sided Gaussian sum bound with an upper variance proxy. -/
theorem projection_tail (b : I→ℝ) {v u : ℝ} (hv : 0<v) (hu : 0≤u)
    (h : (∑ i,(b i)^2)≤v) :
    standard I {Y | u < ∑ i,b i*Y i} ≤ ENNReal.ofReal (exp (-u^2/(2*v))) := by
  let w := weightedVariance b (fun _ => 1)
  have law' : MeasurePreserving (fun Y : I→ℝ => ∑ i,b i*Y i) (standard I) (gaussianReal 0 w) := by
    simpa [w,standard] using normal_projection (fun _ : I => (0:ℝ)) (fun _ => (1:ℝ≥0)) b
  have ge : IsProbabilityMeasure (standard I) := inferInstance
  have M (t : ℝ) := mgf_gaussianReal law'.map_eq t
  have sg : HasSubgaussianMGF (fun Y : I→ℝ => ∑ i,b i*Y i) ⟨v,hv.le⟩ (standard I) := by
    refine ⟨fun t => Integrable.of_integral_ne_zero ((M t).trans_ne (exp_ne_zero _)),?_⟩
    intro t
    rw [M]; apply exp_le_exp.mpr
    have vv : (w:ℝ)≤v := by simpa [w,weightedVariance] using h
    simp only [zero_mul,zero_add,NNReal.coe_mk]
    gcongr
  rw [←MeasureTheory.ofReal_measureReal (μ:=standard I) (s:={Y | u < ∑ i,b i*Y i})]
  apply ENNReal.ofReal_le_ofReal
  have sub : {Y : I→ℝ | u < ∑ i,b i*Y i} ⊆ {Y | u ≤ ∑ i,b i*Y i} := by
    intro Y hY; change u ≤ ∑ i,b i*Y i; apply le_of_lt; exact hY
  exact (measureReal_mono (μ:=standard I) sub).trans (sg.measure_ge_le hu)

private theorem affine_gap_nonpos (μ r a : ℝ) (rp : 0<r) (ap : 0≤a) (X : Cell n n→ℝ) (i j : Fin n) :
    let x := selection (physicalBoard μ r X)
    rowPay (boardOf (physicalBoard μ a X)) x.2 i - colPay (boardOf (physicalBoard μ a X)) x.1 j ≤ 0 := by
  obtain ⟨pr,qr⟩ := selection_optimal X μ rp
  dsimp only
  rw [affine_row _ qr.1,affine_col _ pr.1]
  exact sub_nonpos.mpr (add_le_add_left (mul_le_mul_of_nonneg_left ((qr.2 i).trans (pr.2 j)) ap) _)

theorem conditional_gap (μ σ a d r η ε : ℝ) {k : ℕ} (rp : 0<r) (ap : 0≤σ*a) (hp : 0<η)
    (ep : 0<ε) (kp : 0<k) (bound : (σ*d)^2≤η^2/(k:ℝ)) (X : Cell n n→ℝ)
    (good : Holdout.diffuse (selection (physicalBoard μ r X))) :
    (∫⁻ Y,indicator ε (actualBoard μ σ a d X Y,physicalBoard μ r X) ∂standard _) ≤
      (n:ℝ≥0∞)*n * ENNReal.ofReal (exp (-(ε/4)^2/(2*(32*η^2/n/k)))) := by
  classical
  let x := selection (physicalBoard μ r X)
  let b := fun (z : Cell n n) i => (σ*d)*Holdout.gapWeights x z.1 z.2 i
  let v := 32*η^2/n/k
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have kp' : 0<(k:ℝ) := by exact_mod_cast kp
  have vp : 0<v := by dsimp [v]; positivity
  have coef (z : Cell n n) : ∑ i,(b z i)^2 ≤ v := by
    have g := Holdout.gap_norm x z.1 z.2
    obtain ⟨p,q⟩ := good
    have gg : (∑ i,(Holdout.gapWeights x z.1 z.2 i)^2) ≤ 32/(n:ℝ) := by
      change (∑ i,(x.1 i)^2)≤8/(n:ℝ) at p
      change (∑ i,(x.2 i)^2)≤8/(n:ℝ) at q
      calc
        _ ≤ _ := g
        _ ≤ 2*(8/(n:ℝ)+8/n) := by gcongr
        _ = _ := by ring
    simp only [b,mul_pow,←Finset.mul_sum]
    rw [←mul_pow σ d]
    calc
      _ ≤ (η^2/k)*(32/n) := mul_le_mul bound gg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = v := by dsimp [v]; ring
  let f := fun Y : Cell n n→ℝ => (actualBoard μ σ a d X Y,physicalBoard μ r X)
  have fm : Measurable f := by unfold f actualBoard; fun_prop
  change (∫⁻ Y,(poor ε).indicator (fun _ => (1:ℝ≥0∞)) (f Y) ∂standard _) ≤ _
  rw [lintegral_indicator_const_comp fm (poor_m ε) 1,one_mul]
  have sub : f ⁻¹' poor ε ⊆ ⋃ z : Cell n n, {Y | ε/4 < ∑ i,b z i * Y i} := by
    intro Y hy
    obtain h|⟨i,j,h⟩ := hy
    · exact False.elim (h good)
    refine mem_iUnion.mpr ⟨(i,j),?_⟩
    have gn := affine_gap_nonpos μ r (σ*a) rp ap X i j
    change rowPay _ x.2 i-colPay _ x.1 j ≤ 0 at gn
    change ε/4 < rowPay (boardOf (actualBoard μ σ a d X Y)) x.2 i -
      colPay (boardOf (actualBoard μ σ a d X Y)) x.1 j at h
    rw [←Holdout.gap_score] at h gn
    have eq : (∑ l, Holdout.gapWeights x i j l * boardOf (actualBoard μ σ a d X Y) l.1 l.2) =
      (∑ l, Holdout.gapWeights x i j l * boardOf (physicalBoard μ (σ*a) X) l.1 l.2) +
      ∑ l,b (i,j) l*Y l := by
      rw [←Finset.sum_add_distrib]; apply Finset.sum_congr rfl
      intro l _; dsimp [boardOf,actualBoard,physicalBoard,b]; ring
    rw [eq] at h
    exact lt_of_lt_of_le h (by linarith)
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _z : Cell n n,ENNReal.ofReal (exp (-(ε/4)^2/(2*v))) := Finset.sum_le_sum fun z _ => projection_tail _ vp (by positivity) (coef z)
    _ = _ := by simp [Cell,nsmul_eq_mul,mul_assoc,v]

/-- Joint failure probability for the actual Gaussian pilot tape and the
original iid board. Its dimension threshold and shape constants are uniform
in the center, board variance, observation noise, replication and accuracy. -/
theorem pilot_risk_bound : ∃ C>0, ∃ c>0, ∀ᶠ t : ℕ in atTop, ∀ μ σ η ε : ℝ, 0<σ →
    ∀ hp : 0<η, 0<ε → ∀ k : ℕ, 0<k →
      (∫⁻ A,law (physicalGaussianCells (boardOf A) η hp) (Holdout.poorPilot (boardOf A) ε k)
        ∂Measure.pi (fun _ : Cell (t+1) (t+1) => gaussianReal μ (BlockContrast.sqNN σ))) ≤
        ENNReal.ofReal (C*exp (-c*(t+1))+(t+1:ℝ)^2*exp (-((t+1:ℝ)*k*ε^2)/(1024*η^2))) := by
  obtain ⟨C,cp,c,cp',H⟩ := pilot_energy_bound
  refine ⟨C,cp,c,cp',?_⟩
  filter_upwards [H] with t energy μ σ η ε sp hp ep k kp
  let n := t+1
  let S := standard (Cell n n)
  let d := observationScale η k
  let r := sqrt (σ^2+d^2)
  have hs : 0<σ^2+d^2 := by positivity
  have rp : 0<r := sqrt_pos.mpr hs
  have rs : r^2=σ^2+d^2 := sq_sqrt hs.le
  have le : σ≤r := by nlinarith [sq_nonneg d]
  have kp' : 0<(k:ℝ) := by exact_mod_cast kp
  have np : 0<(n:ℝ) := by dsimp [n]; positivity
  have dp : 0<d := div_pos hp (sqrt_pos.mpr kp')
  have dp2 : d^2=η^2/k := by unfold d observationScale; rw [div_pow,sq_sqrt kp'.le]
  have scaled : (σ*(d/r))^2 ≤ η^2/k := by
    rw [←dp2]; apply sq_le_sq'; · exact (neg_nonpos.mpr dp.le).trans (by positivity)
    rw [←mul_div_assoc,div_le_iff₀ rp]
    nlinarith [mul_nonneg (sub_nonneg.mpr le) dp.le]
  let f := fun X Y : Cell n n→ℝ => indicator ε (actualBoard μ σ (σ/r) (d/r) X Y,physicalBoard μ r X)
  let E := {X : Cell n n→ℝ | ¬Holdout.diffuse (selection (physicalBoard μ r X))}
  have me : MeasurableSet E := by
    exact (Holdout.diffuse_m.preimage (selection_m.comp (by unfold physicalBoard; fun_prop))).compl
  let b : ℝ≥0∞ := (n:ℝ≥0∞)*n * ENNReal.ofReal (exp (-(ε/4)^2/(2*(32*η^2/n/k))))
  have each (X : Cell n n→ℝ) : (∫⁻ Y,f X Y ∂S) ≤ E.indicator (fun _ => (1:ℝ≥0∞)) X+b := by
    by_cases h : X∈E
    · rw [Set.indicator_of_mem h]
      apply le_trans _ (le_add_right le_rfl)
      calc
        _ ≤ ∫⁻ _Y : Cell n n→ℝ, (1:ℝ≥0∞) ∂S := lintegral_mono fun Y => by
          classical
          by_cases hd : (actualBoard μ σ (σ/r) (d/r) X Y,physicalBoard μ r X) ∈ poor ε <;> simp [f,indicator,hd]
        _ = 1 := by simp [S]
    · rw [Set.indicator_of_not_mem h,zero_add]
      exact conditional_gap μ σ (σ/r) (d/r) r η ε rp (by positivity) hp ep kp scaled X (not_not.mp h)
  simp_rw [pilot_risk_integral _ η hp k ε]
  rw [posterior_integral μ σ η sp hp k kp (indicator_m ε)]
  change (∫⁻ X,∫⁻ Y,f X Y ∂S ∂S) ≤ _
  refine (lintegral_mono each).trans ?_
  rw [lintegral_add_left (measurable_const.indicator me),lintegral_indicator_const me,one_mul]
  simp only [lintegral_const,measure_univ,mul_one]
  have eb := energy μ r rp
  have eq : b=ENNReal.ofReal ((t+1:ℝ)^2*exp (-((t+1:ℝ)*k*ε^2)/(1024*η^2))) := by
    unfold b
    rw [ENNReal.ofReal_mul (by positivity)]
    push_cast [n]
    have alg : -(ε/4)^2/(2*(32*η^2/((t:ℝ)+1)/k)) = -(((t:ℝ)+1)*k*ε^2)/(1024*η^2) := by
      field_simp; ring
    rw [alg]
    congr 1
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [pow_two]
  rw [eq,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add_right eb _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.GaussianPilot
