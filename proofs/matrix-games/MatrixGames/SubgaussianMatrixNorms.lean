import MatrixGames.EuclideanDirectionNets
import MatrixGames.AuxiliaryRowLaw
import MatrixGames.ValueMomentsFromTypicalTails

/-! Spectral control for a square iid subgaussian board by two internal
nets of its Euclidean unit sphere. -/
namespace GameUniqueness.SubgaussianBoard
open MeasureTheory ProbabilityTheory Real Residual AuxiliaryRowEnergy Set
open scoped InnerProductSpace BigOperators NNReal
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

private theorem half_net (N : ℕ) : ∃ T : Finset (E N),
    (∀ x∈T, ‖x‖=1) ∧ (T.card:ℝ)≤5^N ∧
    ∀ x : E N, ‖x‖=1 → ∃ y∈T, ‖x-y‖ < 1/2 := by
  obtain ⟨T,h,c,a⟩ := DirectionNet.internal {x : E N | ‖x‖=1}
    (fun x hx => le_of_eq hx) (r:=1/2) (by norm_num)
  refine ⟨T,fun _ hx => h hx,?_,fun x hx => ?_⟩
  · norm_num at c; exact c
  · simpa only [dist_eq_norm] using a x hx

private theorem scalar_net {N : ℕ} (T : Finset (E N))
    (net : ∀ x : E N, ‖x‖=1 → ∃ y∈T, ‖x-y‖<1/2)
    (v : E N) {t : ℝ} (ht : 0≤t) (small : ∀ y∈T, ⟪y,v⟫_ℝ ≤ t) : ‖v‖≤2*t := by
  by_cases hv : v=0
  · simp [hv, ht]
  let u := (‖v‖⁻¹ : ℝ) • v
  obtain ⟨y,hy,close⟩ := net u (norm_smul_inv_norm hv)
  have eqn : ⟪u,v⟫_ℝ=‖v‖ := by
    simp only [u,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hv]; ring
  have b := real_inner_le_norm (u-y) v
  rw [inner_sub_left,eqn] at b
  linarith only [b,small y hy,mul_le_mul_of_nonneg_right close.le (norm_nonneg v)]

private theorem op_net {N : ℕ} (T : Finset (E N))
    (net : ∀ x : E N, ‖x‖=1 → ∃ y∈T, ‖x-y‖<1/2)
    (A : E N →L[ℝ] E N) {t : ℝ} (ht : 0≤t)
    (small : ∀ x∈T, ∀ y∈T, ⟪y,A x⟫_ℝ ≤ t) : ‖A‖≤4*t := by
  have h : ‖A‖≤ ‖A‖*(1/2)+2*t := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨a,ha,hxa⟩ := net x hx
    have hp := scalar_net T net (A a) ht (small a ha)
    have he := (A.le_opNorm (x-a)).trans
      (mul_le_mul_of_nonneg_left hxa.le (norm_nonneg A))
    have e : A (x-a)+A a=A x := by simp
    calc
      ‖A x‖ = ‖A (x-a)+A a‖ := congrArg _ e.symm
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add he hp)
  linarith

noncomputable def operator {N : ℕ} (z : Fin N × Fin N → ℝ) : E N →L[ℝ] E N :=
  (Matrix.toEuclideanLin (fun i j => z (i,j))).toContinuousLinearMap

private theorem form {N : ℕ} (x y : E N) (z : Fin N × Fin N → ℝ) :
    ⟪y,operator z x⟫_ℝ = dot z (fun ij => y ij.1*x ij.2) := by
  change (∑ i, (∑ j, z (i,j)*x j)*y i) = _
  simp only [dot,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros; ring

private theorem unit_energy {N : ℕ} (x : E N) (hx : ‖x‖=1) : energy (fun i => x i)=1 := by
  rw [EuclideanSpace.norm_eq] at hx
  have h := congrArg (fun t : ℝ => t^2) hx
  simpa [energy,Real.norm_eq_abs,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] using h

/-- Both test vectors range over the whole sphere on the left.
No coordinate truncation or deterministic norm assumption is needed. -/
theorem spectral_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ≥0}
    (sg : HasSubgaussianMGF id b μ) (N : ℕ) (t : ℝ) (ht : 0≤t) :
    (Measure.pi fun _ : Fin N × Fin N => μ).real {z | 4*t < ‖operator z‖}
      ≤ (5:ℝ)^(2*N)*exp (-t^2/(2*b)) := by
  classical
  obtain ⟨T,unit,card,net⟩ := half_net N
  let P := Measure.pi fun _ : Fin N × Fin N => μ
  let F (x y : E N) := {z : Fin N × Fin N → ℝ | t ≤ dot z (fun ij => y ij.1*x ij.2)}
  have each (x) (hx : x∈T) (y) (hy : y∈T) : P.real (F x y) ≤ exp (-t^2/(2*b)) := by
    have U : energy (fun ij : Fin N × Fin N => y ij.1*x ij.2)=1 := by
      simp only [energy,Fintype.sum_prod_type,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
      change energy (fun i => y i)*energy (fun j => x j)=1
      rw [unit_energy _ (unit _ hy),unit_energy _ (unit _ hx),mul_one]
    exact (linear_subgaussian (fun _ => μ) (fun _ => sg) _ U).measure_ge_le ht
  have cover : {z | 4*t < ‖operator (N:=N) z‖} ⊆ ⋃ x∈T, ⋃ y∈T, F x y := by
    intro z hz
    apply Classical.byContradiction
    intro h
    apply (not_lt_of_ge (op_net T net (operator z) ht ?_)) hz
    intro x hx y hy
    rw [form]
    apply le_of_lt
    apply lt_of_not_ge
    intro hf
    exact h (mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hy,hf⟩⟩)
  have sums := (measureReal_mono (μ:=P) cover).trans (measureReal_biUnion_finset_le _ _)
  apply sums.trans
  calc
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, exp (-t^2/(2*b)) := Finset.sum_le_sum fun x hx =>
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun y hy => each x hx y hy))
    _ = (T.card:ℝ)^2*exp (-t^2/(2*b)) := by simp; ring
    _ ≤ _ := by rw [mul_comm 2 N,pow_mul]; gcongr

theorem operator_continuous (N : ℕ) : Continuous (@operator N) := by
  let L : (Fin N × Fin N → ℝ) →ₗ[ℝ] (E N →L[ℝ] E N) := {
    toFun := operator
    map_add' := by
      intro x y
      change LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        ((fun i j => x (i,j)) + (fun i j => y (i,j)))) = _
      rw [map_add,map_add]; rfl
    map_smul' := by
      intro c z
      change LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (c • (fun i j => z (i,j)))) = _
      rw [map_smul,map_smul]; rfl }
  exact L.continuous_of_finiteDimensional

theorem frobenius {N : ℕ} (z : Fin N × Fin N → ℝ) : ‖operator z‖^2 ≤ energy z := by
  have hf : 0≤energy z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound : ‖operator z‖ ≤ sqrt (energy z) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _) fun x hx => ?_
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    apply sqrt_le_sqrt
    change (∑ i, (∑ j, z (i,j)*x j)^2) ≤ _
    simp only [energy,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    have s := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => z (i,j)) (fun j => x j)
    simpa only [show (∑ j, x j^2)=1 from unit_energy x hx,mul_one] using s
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq (sq_sqrt hf)

theorem spectral_moments (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ≥0} (hb : 0<b)
    (sg : HasSubgaussianMGF id b μ) (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    ∃ C>0, ∀ N : ℕ, 0<N → let P := Measure.pi fun _ : Fin N × Fin N => μ
      Integrable (fun z => ‖operator z‖^2) P ∧ (∫ z, ‖operator z‖^2 ∂P) ≤ C*N ∧
      Integrable (fun z => ‖operator z‖) P ∧ (∫ z, ‖operator z‖ ∂P) ≤ sqrt C*sqrt N := by
  let a := 1/(32*(b:ℝ))
  have hb' : 0<(b:ℝ) := hb
  have ha : 0<a := by dsimp [a]; positivity
  let C := max 1 (gaussianMomentBound 2 25 a)
  have hC : 0<C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro N hn P
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have sn : 0<sqrt N := sqrt_pos.mpr hn'
  let f := fun z : Fin N × Fin N → ℝ => ‖operator z‖/sqrt N
  have hm := (operator_continuous N).norm.measurable
  have hq : Integrable (fun z => ‖operator z‖^2) P := by
    have maj : Integrable (fun z => energy z) P := by
      apply integrable_finset_sum
      intro j _
      exact (iid_coordinate μ j).integrable_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) μ) |>.2 h₂
    exact maj.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact frobenius z)
  have eqf z : (f z)^(2:ℝ)=‖operator z‖^2/N := by
    rw [Real.rpow_two]; dsimp only [f]; rw [div_pow,sq_sqrt hn'.le]
  have bh := gaussian_tail_integral_bound P f (hm.div_const _) (fun _ => div_nonneg (norm_nonneg _) sn.le)
    (r:=2) (by norm_num) (K:=25) (by norm_num) ha (by simpa only [eqf] using hq.div_const (N:ℝ)) (by
      intro t ht
      let m := 25*exp (-a*t^2)
      by_cases h : 1 ≤ m
      · exact (measureReal_le_one (μ:=P)).trans h
      change P.real {z | t < f z} ≤ m
      have U : {z | t < f z} ⊆ {z | 4*(t*sqrt N/4) < ‖operator z‖} := by
        intro z hz
        change 4*(t*sqrt N/4) < ‖operator z‖
        linarith only [(lt_div_iff₀ sn).mp hz]
      have T := (measureReal_mono (μ:=P) U).trans (spectral_tail μ sg N (t*sqrt N/4) (by positivity))
      have e : -(t*sqrt (N:ℝ)/4)^2/(2*b) = (N:ℝ)*(-a*t^2) := by
        rw [div_pow,mul_pow,sq_sqrt hn'.le]; dsimp [a]; ring
      rw [e,exp_nat_mul,pow_mul,show (5:ℝ)^2=25 by norm_num,←mul_pow] at T
      have small := pow_le_pow_of_le_one (show 0≤m by dsimp [m]; positivity)
        (le_of_not_ge h) (show 1≤N by omega)
      rw [pow_one] at small
      exact T.trans small)
  simp only [eqf,integral_div] at bh
  have bh' := (div_le_iff₀ hn').mp (bh.trans (le_max_right 1 _))
  have L := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hq
  have v := variance_nonneg (fun z => ‖operator z‖) P
  rw [variance_def' L] at v
  refine ⟨hq,bh',L.integrable one_le_two,?_⟩
  rw [←sqrt_mul hC.le]
  apply Real.le_sqrt_of_sq_le
  change 0 ≤ (∫ z, ‖operator z‖^2 ∂P)-(∫ z, ‖operator z‖ ∂P)^2 at v
  linarith only [v,bh']

end GameUniqueness.SubgaussianBoard
