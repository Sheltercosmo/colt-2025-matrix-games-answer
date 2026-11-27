import MatrixGames.LatticeShellProbability
import MatrixGames.DiagonallyScaledCovers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.Floor

/-! A uniform high-probability bound for an iid symmetric board after
dividing each column by its rounded relative Euclidean length. -/
namespace GameUniqueness.ColumnSignRegularization
open MeasureTheory Set Finset Real ActualDeletion Residual
open scoped Classical ENNReal BigOperators InnerProductSpace

variable {I : Type*} [Fintype I]

private theorem sign_sum (w : I → ℝ) :
    ∑ b : I → Bool, exp (∑ i, signScalar (b i)*w i) ≤ (Fintype.card (I → Bool):ℝ)*exp ((∑ i, (w i)^2)/2) := by
  classical
  calc
    _ = ∏ i, ∑ b : Bool, exp (signScalar b*w i) := by
      simp_rw [Real.exp_sum]
      have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset Bool))
        (fun i b => exp (signScalar b*w i))
      simpa only [Fintype.piFinset_univ] using h.symm
    _ ≤ ∏ i, 2*exp ((w i)^2/2) := by
      apply Finset.prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
      intro i _
      have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq (w i)) (by norm_num : (0:ℝ)≤2)
      rw [cosh_eq] at h
      simp [Fintype.sum_bool,signScalar]
      linarith
    _ = _ := by
      rw [prod_mul_distrib,←Real.exp_sum,←sum_div]
      simp

private def flip (b : I → Bool) (z : I → ℝ) (i : I) := signScalar (b i)*z i

private theorem flip_pres (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (b : I → Bool) :
    MeasurePreserving (flip b) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  apply measurePreserving_pi (fun _ => μ) (fun _ => μ)
  intro i
  change MeasurePreserving (fun x : ℝ => signScalar (b i)*x) μ μ
  cases h : b i
  · simpa [flip,signScalar,h] using sym
  · simpa [flip,signScalar,h] using MeasurePreserving.id μ

/-- Signed coordinates may have dependent magnitudes. Invariance under
separate sign flips and a deterministic squared-energy ceiling suffice. -/
private theorem sign_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (w : (I → ℝ) → I → ℝ)
    (hm : ∀ i, Measurable (fun z => w z i))
    (odd : ∀ b z i, w (flip b z) i=signScalar (b i)*w z i) (B t : ℝ)
    (energy : ∀ z, ∑ i,(w z i)^2 ≤ B) :
    (Measure.pi fun _ : I => μ).real {z | t ≤ ∑ i, w z i} ≤ exp (-t+B/2) := by
  classical
  let P := Measure.pi fun _ : I => μ
  let E := {z : I → ℝ | t ≤ ∑ i, w z i}
  let D := (Fintype.card (I → Bool):ℝ)
  have d : 0<D := by dsimp [D]; positivity
  have em : MeasurableSet E := measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => hm i)
  let F (b : I → Bool) := ((flip b) ⁻¹' E).indicator (fun _ => (1:ℝ))
  have fi b : Integrable (F b) P := (integrable_const _).indicator ((flip_pres μ sym b).measurable em)
  have av b : (∫ z, F b z ∂P)=P.real E := by
    rw [show F b=((flip b) ⁻¹' E).indicator (fun _ => (1:ℝ)) from rfl,integral_indicator_const _ ((flip_pres μ sym b).measurable em),smul_eq_mul,mul_one,measureReal_def,
      (flip_pres μ sym b).measure_preimage em.nullMeasurableSet]; rfl
  have point (z) : ∑ b, F b z ≤ D*exp (-t+B/2) := by
    have one (b) : F b z ≤ exp (-t)*exp (∑ i, signScalar (b i)*w z i) := by
      rw [←exp_add]
      by_cases h : z∈ (flip b) ⁻¹' E
      · rw [show F b z=1 from indicator_of_mem h _]
        apply one_le_exp_iff.mpr
        change t ≤ ∑ i,w (flip b z) i at h
        simp only [odd] at h
        linarith only [h]
      · rw [show F b z=0 from indicator_of_not_mem h _]; exact (exp_pos _).le
    apply (sum_le_sum fun b _ => one b).trans
    rw [←mul_sum]
    have H := (sign_sum (w z)).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [energy z] : (∑ i,(w z i)^2)/2≤B/2)) d.le)
    calc
      _ ≤ exp (-t)*(D*exp (B/2)) := mul_le_mul_of_nonneg_left H (exp_pos _).le
      _ = _ := by rw [exp_add]; ring
  have m := integral_mono (integrable_finset_sum _ fun b _ => fi b)
    (integrable_const (μ:=P) (D*exp (-t+B/2))) point
  rw [integral_finset_sum _ fun b _ => fi b,integral_const] at m
  simp only [av,sum_const,card_univ,nsmul_eq_mul,measureReal_univ_eq_one,one_smul] at m
  exact le_of_mul_le_mul_left m d


noncomputable def scale {N : ℕ} (v : Fin N → ℝ) : ℕ := ⌈max 1 (sqrt (energy v/N))⌉₊

noncomputable def profile {N : ℕ} (A : Flat N N) (j : Fin N) := scale fun i => A (i,j)

theorem scale_pos {N : ℕ} (v : Fin N → ℝ) : 0<scale v :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le (le_max_left ..))

private theorem scale_meas (N : ℕ) : Measurable (scale : (Fin N → ℝ) → ℕ) := by
  unfold scale energy
  apply Measurable.nat_ceil
  fun_prop

private theorem profile_flip {N : ℕ} (b : Fin N × Fin N → Bool) (A : Flat N N) (j) :
    profile (flip b A) j=profile A j := by
  have eqn (i) : (flip b A (i,j))^2=(A (i,j))^2 := by
    cases h : b (i,j) <;> simp [flip,signScalar,h]
  simp only [profile,scale,energy,eqn]

private theorem scale_energy {N : ℕ} (hn : 0<N) (v : Fin N → ℝ) :
    ∑ i, (v i/(scale v:ℝ))^2 ≤ N := by
  simp only [div_pow,←sum_div]
  have nn : 0≤energy v/(N:ℝ) := div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg N)
  have hi := (le_max_right (1:ℝ) (sqrt (energy v/N))).trans (Nat.le_ceil _)
  have s := pow_le_pow_left₀ (sqrt_nonneg _) hi 2
  rw [sq_sqrt nn] at s
  change energy v/(scale v:ℝ)^2 ≤ _
  apply (div_le_iff₀ (pow_pos (by exact_mod_cast scale_pos v) 2)).mpr
  exact ((div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<N)).mp s).trans_eq (mul_comm ..)

private abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable def signedSum {N : ℕ} (A : Flat N N) (b : Fin N → Bool) : E N :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun j => ∑ i, signScalar (b i)*(A (i,j)/(profile A j:ℝ))

private theorem hit {N : ℕ} (hn : 0<N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (b : Fin N → Bool) (x : E N) (hx : ‖x‖=1) :
    (law μ N N).real {A | 8*(N:ℝ) ≤ ⟪x,signedSum A b⟫_ℝ} ≤ exp (-8*N+N/2) := by
  let w := fun (A : Flat N N) (ij : Fin N × Fin N) => signScalar (b ij.1)*(A ij/(profile A ij.2:ℝ))*x ij.2
  have odd (p A ij) : w (flip p A) ij=signScalar (p ij)*w A ij := by
    dsimp only [w]; rw [profile_flip]; dsimp only [flip]; ring
  have m (ij) : Measurable (fun A => w A ij) := by
    have pr : Measurable (fun A : Flat N N => profile A ij.2) :=
      (scale_meas N).comp (measurable_pi_lambda _ fun i => measurable_pi_apply (i,ij.2))
    exact (measurable_const.mul ((measurable_pi_apply ij).div (measurable_from_top.comp pr))).mul_const _
  have u : ∑ j, (x j)^2=1 := by
    have v := congrArg (fun t : ℝ => t^2) hx
    simpa [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)] using v
  have bd (A) : ∑ ij, (w A ij)^2 ≤ N := by
    have sg (i : Fin N) : (signScalar (b i))^2=1 := by cases h : b i <;> simp [signScalar,h]
    simp only [w,mul_pow,sg,one_mul,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp_rw [←sum_mul]
    calc
      _ ≤ ∑ j, (N:ℝ)*(x j)^2 := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (scale_energy hn (fun i => A (i,j))) (sq_nonneg _))
      _ = _ := by rw [←mul_sum,u,mul_one]
  have wr (A) : ⟪x,signedSum A b⟫_ℝ=∑ ij,w A ij := by
    change (∑ j, (∑ i, signScalar (b i)*(A (i,j)/(profile A j:ℝ)))*x j)=_
    simp only [w,sum_mul,Fintype.sum_prod_type]
    rw [sum_comm]
  simp_rw [wr]
  simpa only [neg_mul] using sign_tail μ sym w m odd N (8*N) bd

/-- Simultaneous Euclidean bound on all signed sums of normalized rows. -/
theorem signed_tail {N : ℕ} (hn : 0<N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    (law μ N N).real {A | ∃ b, 16*(N:ℝ) < ‖signedSum A b‖} ≤ exp (-(N:ℝ)) := by
  classical
  obtain ⟨T,unit,card,net⟩ := DirectionNet.internal {x : E N | ‖x‖=1}
    (fun x hx => le_of_eq hx) (r:=1/2) (by norm_num)
  let F := fun b (x : E N) => {A : Flat N N | 8*(N:ℝ) ≤ ⟪x,signedSum A b⟫_ℝ}
  have sub : {A : Flat N N | ∃ b, 16*(N:ℝ) < ‖signedSum A b‖} ⊆
      ⋃ b ∈ Finset.univ, ⋃ x ∈ T, F b x := by
    rintro A ⟨b,hb⟩
    let v := signedSum A b
    have hv : v≠0 := by intro h; change 16*(N:ℝ)<‖v‖ at hb; rw [h,norm_zero] at hb; linarith only [hb,show (0:ℝ)≤N by positivity]
    let u := (‖v‖⁻¹ : ℝ) • v
    obtain ⟨x,hx,cl⟩ := net u (norm_smul_inv_norm hv)
    have eqn : ⟪u,v⟫_ℝ=‖v‖ := by
      simp only [u,real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hv]; ring
    have cost := real_inner_le_norm (u-x) v
    rw [inner_sub_left,eqn] at cost
    rw [dist_eq_norm] at cl
    refine mem_iUnion₂.mpr ⟨b,mem_univ b, mem_iUnion₂.mpr ⟨x,hx,?_⟩⟩
    change 8*(N:ℝ)≤⟪x,v⟫_ℝ
    change 16*(N:ℝ)<‖v‖ at hb
    linarith only [cost,hb,mul_le_mul_of_nonneg_right cl.le (norm_nonneg v)]
  have ev (b) : (law μ N N).real (⋃ x∈T,F b x) ≤ (T.card:ℝ)*exp (-8*N+N/2) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    simpa using (sum_le_sum (s:=T) (fun x hx => hit hn μ sym b x (unit hx)))
  have bd := (measureReal_mono (μ:=law μ N N) sub).trans ((measureReal_biUnion_finset_le _ _).trans
    (sum_le_sum fun b _ => ev b))
  have card' : (T.card:ℝ)≤5^N := by norm_num at card; exact card
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,nsmul_eq_mul] at bd
  apply bd.trans
  calc
    _ ≤ (2:ℝ)^N*(5^N*exp (-8*N+N/2)) := by gcongr
    _ ≤ (exp 1)^N*((exp 4)^N*exp (-8*N+N/2)) := by
      gcongr
      · linarith only [Real.add_one_le_exp 1]
      · linarith only [Real.add_one_le_exp 4]
    _ ≤ _ := by
      rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]; linarith


private theorem scale_dom {N : ℕ} (v : Fin N → ℝ) : (scale v:ℝ) ≤ 3+energy v/N := by
  have nn : 0≤energy v/(N:ℝ) := div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg N)
  have h := Nat.ceil_lt_add_one ((zero_le_one : (0:ℝ)≤1).trans
    (le_max_left 1 (sqrt (energy v/N))))
  have sq := sq_sqrt nn
  have le : max 1 (sqrt (energy v/N)) ≤ 2+energy v/N :=
    max_le (by linarith) (by nlinarith only [sq,sq_nonneg (sqrt (energy v/N)-1)])
  change (⌈max 1 (sqrt (energy v/N))⌉₊:ℝ)≤_
  linarith only [h,le]

/-- The integer column profile costs at most an exponential factor. -/
theorem profile_tail {N : ℕ} (hn : 0<N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    (law μ N N).real {A | (4*(3+∫ x : ℝ,x^2 ∂μ))^N < ∏ j, (profile A j:ℝ)} ≤ (1/4:ℝ)^N := by
  classical
  let ν := Measure.pi fun _ : Fin N => μ
  let Q := Measure.pi fun _ : Fin N => ν
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ))
  let σ := ∫ x : ℝ, x^2 ∂μ
  have ns : 0≤σ := integral_nonneg fun _ => sq_nonneg _
  let g := fun v : Fin N → ℝ => 3+energy v/N
  let c : ℝ := 3+σ
  have cp : 0<c := by dsimp [c]; positivity
  have gn v : 0≤g v := by
    dsimp only [g,energy]; positivity
  have ei (i : Fin N) : Integrable (fun v : Fin N → ℝ => (v i)^2) ν := by
    exact ((AuxiliaryRowEnergy.coordinate (fun _ : Fin N => μ) i).integrable_comp
      ((measurable_id.pow_const 2).aestronglyMeasurable)).mpr h₂
  have em (i : Fin N) : (∫ v : Fin N → ℝ, (v i)^2 ∂ν) = σ := by
    have h := integral_map (μ:=ν) (f:=fun x : ℝ => x^2) (measurable_pi_apply i).aemeasurable
      ((measurable_id.pow_const 2).aestronglyMeasurable)
    rw [(AuxiliaryRowEnergy.coordinate (fun _ : Fin N => μ) i).map_eq] at h
    exact h.symm
  have en : Integrable energy ν := integrable_finset_sum _ (fun i _ => ei i)
  have gi : Integrable g ν := (integrable_const _).add (en.div_const _)
  have ge : (∫ v, g v ∂ν)=c := by
    rw [show g=fun v => 3+energy v/N from rfl,integral_add (integrable_const _) (en.div_const _),
      integral_const,measureReal_univ_eq_one,one_smul,integral_div]
    unfold energy
    rw [integral_finset_sum _ (fun i _ => ei i)]
    simp only [em,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [c]; field_simp [show (N:ℝ)≠0 by exact_mod_cast hn.ne']
  let F := fun v : Fin N → Fin N → ℝ => ∏ j, g (v j)
  letI : MeasureSpace (Fin N → ℝ) := ⟨ν⟩
  letI : SigmaFinite (volume : Measure (Fin N → ℝ)) := inferInstanceAs (SigmaFinite ν)
  have fi : Integrable F Q := Integrable.fintype_prod_dep (f:=fun _ : Fin N => g) fun _ => gi
  have fmean : (∫ v, F v ∂Q) = c^N := by
    have h := integral_fintype_prod_eq_prod (Fin N) (fun _ : Fin N => g)
    change (∫ v, F v ∂Q) = ∏ _ : Fin N, ∫ v, g v ∂ν at h
    simpa [ge] using h
  have mk := mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=F) (ae_of_all _ fun _ =>
    prod_nonneg (fun _ _ => gn _)) fi ((4*c)^N)
  rw [fmean] at mk
  let E := {v : Fin N → Fin N → ℝ | (4*c)^N ≤ F v}
  have le : Q.real E ≤ (1/4:ℝ)^N := by
    apply le_of_mul_le_mul_left (a:= (4*c)^N) _ (by positivity)
    apply mk.trans_eq
    rw [←mul_pow]; congr 1; ring
  have mp := (AuxiliaryRowEnergy.curry_board (R:=Fin N) (C:=Fin N) μ).comp
    (TieRates.iid_restrict μ (Equiv.prodComm (Fin N) (Fin N)).toEmbedding)
  let C := fun (A : Flat N N) j (i : Fin N) => A (i,j)
  have inc : {A : Flat N N | (4*c)^N < ∏ j,(profile A j:ℝ)} ⊆ C ⁻¹' E := by
    intro A h
    exact h.le.trans (prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun j _ => scale_dom (fun i => A (i,j)))
  exact (measureReal_mono (μ:=law μ N N) inc).trans ((ENNReal.toReal_mono (measure_ne_top Q _)
    (mp.measure_preimage_le E)).trans le)


private theorem emb_sum_le {a b : ℕ} (I : Fin a ↪ Fin b) (f : Fin b → ℝ) (hf : ∀ i,0≤f i) :
    (∑ i, f (I i)) ≤ ∑ j,f j := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ (Finset.univ.map I))
    (fun j _ _ => hf j)
  simpa only [Finset.sum_map,Function.comp_apply] using h

/-- The signed-row estimate controls every square submatrix, in the
Euclidean metric dilated by its selected integer column weights. -/
theorem submatrix {N : ℕ} (A : Flat N N) (h : ∀ b, ‖signedSum A b‖≤16*(N:ℝ))
    (s : ℕ) (I J : Fin s ↪ Fin N) (x : LatticeShellProbability.E s) :
    (∑ i, |LatticeShellProbability.pay A I J x i|) ≤
      16*N*‖DiagonalCover.dilate (fun j => (profile A (J j):ℝ)) x‖ := by
  classical
  let v (i : Fin N) := ∑ j, x j*A (i,J j)
  let b (i : Fin N) := decide (0≤v i)
  let S := signedSum A b
  let vec : E s := (WithLp.equiv 2 (Fin s → ℝ)).symm (fun j => S (J j))
  let w := DiagonalCover.dilate (fun j => (profile A (J j):ℝ)) x
  have size : ‖vec‖ ≤ ‖S‖ := by
    simp only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]
    exact sqrt_le_sqrt (emb_sum_le J (fun j => (S j)^2) (fun j => sq_nonneg _))
  have ab (i) : |v i|=signScalar (b i)*v i := by
    by_cases q : 0≤v i
    · simp [signScalar,b,q,abs_of_nonneg q]
    · simp [signScalar,b,q,abs_of_neg (lt_of_not_ge q)]
  have eqn : ∑ i, |v i|=⟪w,vec⟫_ℝ := by
    change (∑ i, |v i|)=∑ j, S (J j)*w j
    simp_rw [ab]
    dsimp only [v]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    change _ = (∑ i,signScalar (b i)*(A (i,J j)/(profile A (J j):ℝ)))*w j
    rw [sum_mul,show w j=(profile A (J j):ℝ)*x j from DiagonalCover.apply_coord ..]
    apply sum_congr rfl
    intro i _
    have nz : (profile A (J j):ℝ)≠0 := by exact_mod_cast (scale_pos (fun i => A (i,J j))).ne'
    field_simp [nz]; ring
  apply (emb_sum_le I (fun i => |v i|) (fun i => abs_nonneg _)).trans
  rw [eqn]
  exact (real_inner_le_norm w vec).trans ((mul_le_mul_of_nonneg_left (size.trans (h b))
    (norm_nonneg w)).trans_eq (mul_comm ..))

end GameUniqueness.ColumnSignRegularization
