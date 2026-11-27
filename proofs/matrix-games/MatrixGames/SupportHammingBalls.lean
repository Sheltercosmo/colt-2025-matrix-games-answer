import MatrixGames.RowDeletedFeasibleDiameter

/-! An approximate simplex vector determines a single thresholded set. Its
Hamming distance to every sparse simplex vector in the same deleted-board
feasible set is small. The center may itself have full positive support. -/
namespace GameUniqueness.DeletedFeasibleGeometry
open Real Set Finset MeasureTheory ProbabilityTheory ActualDeletion ActualSupport
  Residual ValueFromShape RowDeletionExclusion
open scoped Classical Topology symmDiff

noncomputable def heavy {N : ℕ} (w : Fin N → ℝ) (τ : ℝ) :=
  Finset.univ.filter (fun i => τ ≤ (N:ℝ)*w i)

private theorem gaussian_tail_near_zero (ε : ℝ) (he : 0<ε) :
    ∃ d>0, 1/2-ε ≤ (gaussianReal 0 1).real (Ioi d) := by
  let γ := gaussianReal 0 1
  letI : NoAtoms γ := ⟨fun x => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)⟩
  have op : γ.real (Iio 0)=γ.real (Iic 0) := congrArg ENNReal.toReal (measure_congr Iio_ae_eq_Iic)
  have eq := CentralCDF.cdf_symm γ GaussianBridge.gaussian_neg 0
  rw [neg_zero,op] at eq
  obtain ⟨r,hr,near⟩ := Metric.continuousAt_iff.mp ((ScoreInversion.continuous_cdf γ).continuousAt (x:=0)) ε he
  refine ⟨r/2,half_pos hr,?_⟩
  have c := near (show dist (r/2) 0 <r by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]; linarith)
  rw [Real.dist_eq] at c
  rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one]
  change 1/2-ε ≤ 1-γ.real (Iic (r/2))
  linarith only [(abs_lt.mp c).2,eq]

/-- Uniformly in the dimension, almost one half of the simplex weights
exceed a fixed multiple of 1/N at sufficiently small shape tolerance. -/
theorem many_heavy (ε : ℝ) (he : 0<ε) :
    ∃ τ>0, ∃ η>0, ∀ N : ℕ, 0<N → ∀ w : Fin N → ℝ, Close w η →
      (1/2-ε)*N ≤ ((heavy w τ).card:ℝ) := by
  obtain ⟨d,hd,md⟩ := gaussian_tail_near_zero (ε/2) (half_pos he)
  let τ := d/2
  have ht : 0<τ := half_pos hd
  refine ⟨τ,ht,τ*(ε/2),by positivity,?_⟩
  intro N hn w hw
  obtain ⟨u,P,unit,mass,eqw,idx,gauss,cheap⟩ := hw
  let ν := (P : Measure (Fin N × ℝ))
  let S := heavy w τ
  let D : Set (Fin N × ℝ) := Prod.snd ⁻¹' Ioi d
  let E : Set (Fin N × ℝ) := ⋃ i∈S, Prod.fst ⁻¹' {i}
  let f := fun z : Fin N × ℝ => |sqrt N*u z.1 - sqrt 2*max z.2 0|
  let F := {z | τ≤f z}
  have pr : MeasurePreserving Prod.fst ν (ν.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have pg : MeasurePreserving Prod.snd ν (gaussianReal 0 1) := ⟨measurable_snd,gauss⟩
  have gi : Integrable (fun z : ℝ => sqrt 2*max z 0) (gaussianReal 0 1) := by
    apply Integrable.of_integral_ne_zero
    rw [Shape.gaussian_direction_mean]; positivity
  have bi : Integrable (fun z : Fin N × ℝ => sqrt N*u z.1) ν :=
    (pr.integrable_comp (measurable_of_finite (fun i => sqrt N*u i)).aestronglyMeasurable).2 Integrable.of_finite
  have fi : Integrable f ν := (bi.sub ((pg.integrable_comp gi.aestronglyMeasurable).2 gi)).abs
  have mark := mul_meas_ge_le_integral_of_nonneg (f:=f) (ae_of_all _ fun _ => abs_nonneg _) fi τ
  have small : ν.real F ≤ ε/2 := le_of_mul_le_mul_left (mark.trans cheap) ht
  have costD : ν.real D=(gaussianReal 0 1).real (Ioi d) :=
    congrArg ENNReal.toReal (pg.measure_preimage measurableSet_Ioi.nullMeasurableSet)
  have vals (i : Fin N) : ν.real (Prod.fst ⁻¹' {i})=(N:ℝ)⁻¹ :=
    (congrArg ENNReal.toReal (pr.measure_preimage (measurableSet_singleton i).nullMeasurableSet)).trans (idx i)
  have cardE : ν.real E ≤ S.card/(N:ℝ) := by
    simpa [E,vals,nsmul_eq_mul,div_eq_mul_inv] using
      (measureReal_biUnion_finset_le (μ:=ν) S (fun i => Prod.fst ⁻¹' {i}))
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin N => (1:ℝ)) u
  have len : (∑ i,u i) ≤ sqrt N := by simpa [unit] using cs
  have sq := sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have root : 1 ≤ sqrt 2 := by rw [←sqrt_one]; exact sqrt_le_sqrt (by norm_num)
  have inc : D⊆E∪F := by
    intro z hz
    by_cases h : τ≤f z
    · exact Or.inr h
    apply Or.inl
    have hd' : d < z.2 := hz
    have cost := (abs_lt.mp (lt_of_not_ge h)).1
    change -τ < sqrt N*u z.1-sqrt 2*max z.2 0 at cost
    rw [max_eq_left (hd.le.trans hd'.le)] at cost
    have z' := mul_le_mul_of_nonneg_right root (hd.le.trans hd'.le)
    have hi : τ≤sqrt N*u z.1 := by dsimp [τ] at *; linarith only [z',cost,hd']
    apply mem_iUnion₂.mpr ⟨z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    change τ ≤ (N:ℝ)*w z.1
    rw [eqw,←mul_div_assoc,le_div_iff₀ mass]
    have v := mul_le_mul_of_nonneg_left hi (sqrt_nonneg (N:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_left len ht.le,v,congrArg (fun a : ℝ => a*u z.1) sq]
  have h := (measureReal_mono (μ:=ν) inc).trans ((measureReal_union_le _ _).trans (add_le_add cardE small))
  rw [costD] at h
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp
  linarith only [md,h]

/-- The number of centers' thresholded coordinates lost by a nonnegative
simplex vector is controlled by their squared Euclidean distance. -/
theorem missed_weight {N : ℕ} (hn : 0<N) (x y : Fin N → ℝ) (hy : IsStrategy y)
    (τ : ℝ) (ht : 0<τ) :
    (((heavy x τ \ support y).card:ℝ)/N)*τ^2 ≤ (N:ℝ)*energy (x-y) := by
  let S := heavy x τ \ support y
  have cmp (i) (hi : i∈S) : τ^2≤((N:ℝ)*(x i-y i))^2 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
    have ax := (Finset.mem_filter.mp h₁).2
    have yy : y i=0 := le_antisymm (le_of_not_gt (fun pos => h₂ (Finset.mem_filter.mpr ⟨mem_univ _,pos⟩))) (hy.1 i)
    rw [yy,sub_zero]
    exact pow_le_pow_left₀ ht.le ax 2
  have lo := Finset.sum_le_sum cmp
  have up := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => sq_nonneg ((N:ℝ)*(x i-y i)))
  have bd := lo.trans up
  simp only [Finset.sum_const,nsmul_eq_mul,mul_pow,←Finset.mul_sum] at bd
  change (S.card:ℝ)/N*τ^2 ≤ (N:ℝ)*energy (x-y)
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact bd.trans_eq (by simp [energy,Pi.sub_apply]; ring)

/-- When a member's exact support size is at most (1/2+e)N, the one-sided
estimate and the lower cardinality of the center control both discrepancies. -/
theorem hamming_cover {N : ℕ} (hn : 0<N) (x y : Fin N → ℝ) (hy : IsStrategy y)
    (S : Finset (Fin N)) (hs : support y ⊆ S) {τ e : ℝ} (ht : 0<τ) (large : (1/2-e)*N ≤ ((heavy x τ).card:ℝ))
    (sparse : (S.card:ℝ) ≤ (1/2+e)*N)
    (near : (N:ℝ)*energy (x-y) ≤ e*τ^2) :
    (((heavy x τ ∆ S).card:ℝ)) ≤ 4*e*N := by
  let H := heavy x τ
  have l := (le_of_mul_le_mul_right ((missed_weight hn x y hy τ ht).trans near) (sq_pos_of_pos ht))
  have miss : ((H \ S).card:ℝ) ≤ e*N := (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl H) hs))).trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mp l)
  have ij := Finset.card_sdiff_add_card H S
  have ji := Finset.card_sdiff_add_card S H
  rw [Finset.union_comm] at ji
  have eq : ((H \ S).card:ℝ)+S.card=((S \ H).card:ℝ)+H.card := by exact_mod_cast ij.trans ji.symm
  have bd : ((H ∆ S).card:ℝ) ≤ ((H \ S).card:ℝ)+((S \ H).card:ℝ) := by
    exact_mod_cast Finset.card_union_le (H \ S) (S \ H)
  change (1/2-e)*N ≤ (H.card:ℝ) at large
  change (S.card:ℝ) ≤ (1/2+e)*N at sparse
  change ((H ∆ S).card:ℝ) ≤ _
  linarith only [eq,miss,large,sparse,bd]

private theorem good_mono {n r : ℕ} {η θ b : ℝ} (he : 0≤η) (ht : η≤θ)
    {z : Flat (n+1) (n+1)} (hz : z∉badAfter n η b r) : z∉badAfter n θ b r := by
  rintro ⟨u,nn,en,sep,T,hr,rows⟩
  exact hz ⟨u,nn,en,(fun Q hi pf pg => (pow_le_pow_left₀ he ht 2).trans (sep Q hi pf pg)),T,hr,rows⟩

/-- A single thresholded member supplies the same Hamming-ball center
for every near-feasible strategy, and for every permitted support superset. -/
theorem local_ball (e : ℝ) (he : 0<e) :
    ∃ τ>0, ∃ η>0, ∀ (n r : ℕ) (z : Flat (n+1) (n+1)) (T : Finset (Fin (n+1))) (b : ℝ),
    0≤b → T.card≤r → z∉badAfter n η b r → ∀ x∈feasible z T b, ∀ y∈feasible z T b,
    ∀ S : Finset (Fin (n+1)), support y ⊆ S → (S.card:ℝ) ≤ (1/2+e)*(n+1:ℕ) →
      ((S ∆ heavy x τ).card:ℝ) ≤ 4*e*(n+1:ℕ) := by
  obtain ⟨τ,hτ,θ,hθ,large⟩ := many_heavy e he
  obtain ⟨ψ,hψ,diam⟩ := diameter (e*τ^2) (by positivity)
  let η := min θ ψ
  have hη : 0<η := lt_min hθ hψ
  refine ⟨τ,hτ,η,hη,?_⟩
  intro n r z T b hb hr hz x hx y hy S hs cap
  have rich := large _ (Nat.succ_pos n) x ((close_of_feasible hb hη hr hz hx).mono (min_le_left ..))
  have dist := diam n r z T b hb hr (good_mono hη.le (min_le_right ..) hz) x hx y hy
  rw [symmDiff_comm]
  exact hamming_cover (Nat.succ_pos n) x y hy.1 S hs hτ rich cap dist.le

end GameUniqueness.DeletedFeasibleGeometry
