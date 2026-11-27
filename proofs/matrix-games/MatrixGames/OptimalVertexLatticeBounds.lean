import MatrixGames.DyadicShellExclusion
import MatrixGames.InitialLatticeBand
import MatrixGames.SupportLimitsFromVertexBounds

noncomputable section
namespace GameUniqueness.VertexLatticeBounds
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport
  FairLatticeAnticoncentration WeightedChar LatticeShellProbability ShellUnion ValueFromShape AtomicBridge
open scoped Topology BigOperators ENNReal

abbrev η : ℝ := 1/(2*sqrt π)
abbrev γ : ℝ := η/2
abbrev d : ℝ := η/8

/-- All target levels are included, so the bound also holds after conditioning
on a board-dependent choice of level. -/
def badVertices (μ : Measure ℝ) (N : ℕ) (u c : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q y, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧ u*N≤((support q).card:ℝ) ∧
    exp (-c*N) < (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=y}}

private theorem sum_ordered {N k : ℕ} (S : Finset (Fin N)) (h : S.card=k)
    (f : Fin N → ℝ) (off : ∀ j, j∉S → f j=0) : (∑ i, f (ordered S h i))=∑ j,f j := by
  calc _ = ∑ i : S, f i := (S.orderIsoOfFin h).toEquiv.sum_comp (fun i : S => f i)
       _ = ∑ i ∈ S, f i := by rw [← Finset.sum_attach S,Finset.attach_eq_univ]
       _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => off j hj)

/-- An optimum whose structure avoids every dense mask resonance retains
the full-dimensional avoidance estimate at the largest tested frequency. -/
theorem vertex_direction {N : ℕ} (hn : 0<N) (A : Flat N N) {u α T v : ℝ} {p q : Fin N → ℝ}
    (hp : RowOptimalAt (readBoard A) v p) (hq : IsVertex (ColOptimalAt (readBoard A) v) q)
    (large : u*N≤((support q).card:ℝ)) (close : Close q η)
    (safe : A ∉ bad u γ α (d*sqrt N) T) :
    ∃ x : Fin N → ℝ, 0<∑ j,x j ∧ q=(fun j => x j/(∑ j,x j)) ∧ avoids x γ α T := by
  classical
  obtain ⟨x,nonneg,unit,mass,normed,ini⟩ := InitialLatticeBand.of_shape hn q hq.1.1.1 close
  refine ⟨x,mass,normed,?_⟩
  by_contra fail
  apply safe
  obtain ⟨I,rows,sz,_⟩ := optimal_vertex_square_basis hp hq
  let S := support q
  let J := ordered S sz.symm
  let R := ordered I rfl
  let z : E I.card := (WithLp.equiv 2 (Fin I.card → ℝ)).symm (fun j => x (J j))
  have xi (j) (hj : j∉S) : x j=0 := by
    have qj : q j=0 := le_antisymm (le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hq.1.1.1 j)
    rw [normed] at qj
    exact (div_eq_zero_iff.mp qj).resolve_right mass.ne'
  have eqE (t : ℝ) : latticeEnergy (fun j => z j) t=latticeEnergy x t := by
    apply sum_ordered S sz.symm (fun j => (t*x j-(round (t*x j):ℝ))^2)
    intro j hj; simp [xi j hj]
  have nrm : ‖z‖=1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    change sqrt (∑ j, x (J j)^2)=1
    rw [sum_ordered S sz.symm (fun j => x j^2) (by intro j hj; simp [xi j hj]),unit,sqrt_one]
  refine ⟨I,S,sz.symm,by simpa only [sz] using large,z,nrm,fun j => nonneg _,?_,?_,v*(∑ j,x j),?_⟩
  · intro t ht; rw [eqE]; exact ini α t ht
  · exact fun h => fail (fun t ht => by rw [←eqE]; exact h t ht)
  · intro i
    have on : rowPay (readBoard A) q (R i)=v :=
      (Finset.mem_filter.mp (rows (I.orderEmbOfFin_mem rfl i))).2
    rw [normed] at on
    unfold rowPay at on
    simp only [mul_div_assoc',←Finset.sum_div,div_eq_iff mass.ne'] at on
    change (∑ j, x (J j)*A (R i,J j))=_
    rw [sum_ordered S sz.symm (fun j => x j*A (R i,j)) (by intro j hj; simp [xi j hj])]
    simpa only [readBoard,mul_comm] using on

private theorem normalized_point (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    {q x : Fin N → ℝ} (mass : 0<∑ j,x j) (ns : q=(fun j => x j/(∑ j,x j))) (y : ℝ) :
    (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=y} = (projectionLaw μ x).real {y*(∑ j,x j)} := by
  unfold projectionLaw Measure.real
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  congr 2
  ext r
  change (∑ j,r j*q j)=y ↔ (∑ j,x j*r j)=y*(∑ j,x j)
  rw [ns]
  simp only [mul_div_assoc',←Finset.sum_div,div_eq_iff mass.ne',mul_comm]

/-- On an exponential upper frequency and square-root absolute lattice
tolerance, each projected atom is exponentially small. -/
theorem point_rate (μ : Measure ℝ) [IsProbabilityMeasure μ] {C c H κ rate : ℝ}
    (hC : 0<C) (hc : 0<c) (hH : 0<H) (hκ : 0<κ) (hrate : 0<rate)
    (anti : window μ γ C c H) :
    ∃ e>0, ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → ℝ,
      avoids x γ (κ*sqrt N) (exp (rate*N)) →
      ∀ y : ℝ, (projectionLaw μ x).real {y}≤exp (-e*N) := by
  let e := min rate (c*κ^2)/2
  have he : 0<e := half_pos (lt_min hrate (mul_pos hc (sq_pos_of_pos hκ)))
  refine ⟨e,he,?_⟩
  have grow := (tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop he)).eventually_ge_atTop (C*(H+1))
  filter_upwards [grow,eventually_ge_atTop 1] with N room hn
  intro x hx y
  let r := H/exp (rate*N)
  have hr : 0<r := div_pos hH (exp_pos _)
  have h := anti hn x hr (show H≤exp (rate*N)*r by dsimp [r]; field_simp) hx y
  letI : IsProbabilityMeasure (projectionLaw μ x) := by
    unfold projectionLaw; apply isProbabilityMeasure_map; apply Measurable.aemeasurable; fun_prop
  apply ((measureReal_mono (μ:=projectionLaw μ x) (show {y} ⊆ {z | |z-y|≤r} by simp [hr.le])).trans h).trans
  have n0 := Nat.cast_nonneg (α:=ℝ) N
  have l : 2*e≤rate := by dsimp [e]; linarith only [min_le_left rate (c*κ^2)]
  have l' : 2*e≤c*κ^2 := by dsimp [e]; linarith only [min_le_right rate (c*κ^2)]
  have rle : r≤H*exp (-(2*e)*N) := by
    rw [show r=H*exp (-rate*N) by simp only [r,neg_mul,exp_neg,div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg l) n0)) hH.le
  have cle : exp (-c*(κ*sqrt N)^2)≤exp (-(2*e)*N) := by
    rw [mul_pow,sq_sqrt n0,← mul_assoc,←neg_mul]
    apply exp_le_exp.mpr
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg l') n0
  calc _ ≤ C*((H+1)*exp (-(2*e)*N)) := by rw [add_mul,one_mul]; gcongr
       _ = (C*(H+1))*exp (-(2*e)*N) := by ring
       _ ≤ exp (e*N)*exp (-(2*e)*N) := mul_le_mul_of_nonneg_right room (exp_pos _).le
       _ = _ := by rw [←exp_add]; congr 1; ring

/-- The profile is shared by every mask. Its complement is charged once. -/
def profile (μ : Measure ℝ) : Prop :=
  ∃ (G : ∀ N : ℕ, Set (Flat N N)) (M Q : ℝ), 0≤M ∧ 0<Q ∧ fixedCost μ γ M Q G ∧
    ∃ L>0, ∃ b>0, ∀ᶠ N : ℕ in atTop, (law μ N N).real (G N)ᶜ ≤ L*exp (-b*N)

theorem vertices (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (prof : profile μ)
    (u : ℝ) (hu : 0<u) :
    ∃ e>0, ∃ K>0, ∃ f>0, ∀ᶠ n : ℕ in atTop, let N := n+1
      (iidColumns μ N).real (badVertices μ N u e)≤K*exp (-f*N) := by
  obtain ⟨G,M,Q,hM,hQ,fixed,L,hL,b,hb,tail⟩ := prof
  obtain ⟨C,hC,c,hc,H,hH,win⟩ := window_of_symmetry μ sym (LowFrequency.nontriv_of_second_pos μ hv)
    (show 0<γ by dsimp [γ,η]; positivity)
  obtain ⟨κ,hκ,rate,hrate,B,hB,shells⟩ := exclusion μ hu (show 0<d by dsimp [d,η]; positivity)
    hM hQ hC hc hH win G fixed
  obtain ⟨e,he,atoms⟩ := point_rate μ hC hc hH hκ hrate win
  obtain ⟨P,hP,a,ha,shape⟩ := GeneralValueTails.all_optimizers_shape μ sym h₂ hv geom η (by dsimp [η]; positivity)
  let f := min a (min b 1)
  refine ⟨e,he,P+L+B,by positivity,f,lt_min ha (lt_min hb zero_lt_one),?_⟩
  have succ := tendsto_add_atTop_nat 1
  filter_upwards [shape,succ.eventually tail,succ.eventually shells,succ.eventually atoms] with n geomN tailN shellN point
  let N := n+1
  let F := fun A : Fin N → Fin N → ℝ => fun ij : Fin N × Fin N => A ij.1 ij.2
  let Z := {z : Flat N N | ¬((∀ p, RowOptimalAt (readBoard z) (Selector.v (readBoard z)) p → Close p η) ∧
    (∀ q, ColOptimalAt (readBoard z) (Selector.v (readBoard z)) q → Close q η))}
  let E := @bad N u γ (κ*sqrt N) (d*sqrt N) (exp (rate*N))
  let S := (Z ∪ (G N)ᶜ) ∪ (G N∩E)
  have inc : badVertices μ N u e ⊆ F ⁻¹' S := by
    rintro A ⟨v,p,q,y,hp,hq,sz,too⟩
    by_contra no
    have zw : F A∉Z := fun h => no (Or.inl (Or.inl h))
    have g : F A∈G N := Classical.byContradiction (fun h => no (Or.inl (Or.inr h)))
    have safe : F A∉E := fun h => no (Or.inr ⟨g,h⟩)
    have hshape := Classical.not_not.mp zw
    have op := Selector.optimal A
    have eq := saddle_value_unique hp hq.1 op.1 op.2
    have close : Close q η := hshape.2 q (eq ▸ hq.1)
    obtain ⟨x,mass,normed,sep⟩ := vertex_direction (Nat.succ_pos n) (F A) hp hq sz close safe
    rw [normalized_point μ mass normed y] at too
    exact (not_lt_of_ge (point x sep _)) too
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  have mp : (iidColumns μ N).real (F ⁻¹' S)=(law μ N N).real S :=
    congrArg ENNReal.toReal ((iidColumns_flatten μ N).measure_preimage_equiv S)
  have pr := ((measureReal_mono (μ:=iidColumns μ N) inc).trans_eq mp).trans
    ((measureReal_union_le (μ:=law μ N N) (Z∪(G N)ᶜ) (G N∩E)).trans
      (add_le_add_right (measureReal_union_le Z (G N)ᶜ) _))
  have decay (t : ℝ) (leq : f≤t) : exp (-t*N) ≤ exp (-f*N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg leq) (Nat.cast_nonneg _))
  have z : (law μ N N).real Z≤P*exp (-f*N) := by
    apply (show (law μ N N).real Z≤P*exp (-a*N) by simpa [N,Z] using geomN).trans
    exact mul_le_mul_of_nonneg_left (decay a (min_le_left ..)) hP.le
  have t : (law μ N N).real (G N)ᶜ≤L*exp (-f*N) :=
    tailN.trans (mul_le_mul_of_nonneg_left (decay b ((min_le_right ..).trans (min_le_left ..))) hL.le)
  have s : (law μ N N).real (G N∩E)≤B*exp (-f*N) := by
    apply shellN.trans
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_left (decay 1 ((min_le_right ..).trans (min_le_right ..))) hB.le
  exact (pr.trans (add_le_add (add_le_add z t) s)).trans_eq (by ring)

/-- The same one-sided theorem discharges the input to the original-board
support fluctuations and its variance limit. -/
theorem rare (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (prof : profile μ) :
    ScreenedSurplus.rareStructuredSurplus μ := by
  obtain ⟨e,he,K,hK,f,hf,H⟩ := vertices μ sym h₂ hv geom prof (1/4) (by norm_num)
  apply ScreenedSurplus.rare_of_vertices μ (a:=1/4) (by norm_num) he hK hf
  filter_upwards [H] with n bound
  let N := n+1
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  apply (measureReal_mono (μ:=iidColumns μ N) ?_ (measure_ne_top _ _)).trans bound
  rintro A ⟨v,p,q,hp,hq,sz,h⟩
  exact ⟨v,p,q,v,hp,hq,sz,h⟩

end GameUniqueness.VertexLatticeBounds
