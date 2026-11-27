import MatrixGames.WinningStrategyShape
import MatrixGames.ClippedMarginTransfer
import MatrixGames.SubgaussianMatrixNorms
import MatrixGames.SmoothFiniteMinimax

/-! Transfer an expected finite minimax margin to exponential exclusion of
all bad approximate feasible directions on the original iid board. -/
namespace GameUniqueness.GaussianExclusion
open MeasureTheory ProbabilityTheory Real Filter Set Finset GaussianBridge Residual Shape
  ActualSupport ActualDeletion SmoothMinimax SubgaussianBoard
open scoped Topology NNReal BigOperators

def directions (n : ℕ) (η : ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | (∀ i, 0≤x i) ∧ energy x=1 ∧ separated n η x}

/-- Primal and dual test families for the expectation comparison. -/
structure RawGrid (N : ℕ) (S : Set (Fin N → ℝ)) (ρ L : ℝ) where
  I : Type
  J : Type
  rows : Fintype I
  cols : Fintype J
  rows_ne : Nonempty I
  cols_ne : Nonempty J
  w : I → Fin N → ℝ
  y : J → Fin N → ℝ
  w_unit : ∀ i, energy (w i)=1
  y_len : ∀ j, length₂ (y j)≤1
  y_cap : ∀ j k, 0 ≤ y j k ∧ y j k ≤ L/sqrt N
  near : ∀ x∈S, ∃ i, length₂ (w i-x)≤ρ

attribute [instance] RawGrid.rows RawGrid.cols RawGrid.rows_ne RawGrid.cols_ne

noncomputable def RawGrid.score {N S ρ L} (G : RawGrid N S ρ L) (z : Flat N N) :=
  finiteMinMax (fun i j => dot (G.y j) (rowPay (readBoard z) (G.w i)))

def gain (μ : Measure ℝ) : Prop := ∀ η>0, ∃ m>0, ∃ L>0, ∀ ρ>0,
    ∀ᶠ n : ℕ in atTop, (directions n η).Nonempty →
      ∃ G : RawGrid (n+1) (directions n η) ρ L,
        m*sqrt (n+1:ℕ) ≤ ∫ z, G.score z ∂law μ (n+1) (n+1)

private theorem energy_nonneg {N : ℕ} (x : Fin N → ℝ) : 0≤energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem len_norm {N : ℕ} (x : E N) : ‖x‖=length₂ (fun j => x j) := by
  rw [EuclideanSpace.norm_eq]
  simp only [length₂,energy,Real.norm_eq_abs,sq_abs]

private theorem row_len {N : ℕ} (z : Flat N N) (x : Fin N → ℝ) :
    length₂ (rowPay (readBoard z) x) ≤ ‖operator z‖*length₂ x := by
  let v : E N := (WithLp.equiv 2 _).symm x
  have h := (operator z).le_opNorm v
  rw [len_norm,len_norm v] at h
  exact h

private theorem form_diff {N : ℕ} (z : Flat N N) (y u x : Fin N → ℝ)
    (hy : length₂ y≤1) {ρ : ℝ} (close : length₂ (u-x)≤ρ) :
    dot y (rowPay (readBoard z) u) ≤ dot y (rowPay (readBoard z) x)+‖operator z‖*ρ := by
  let v := rowPay (readBoard z) (u-x)
  have eqn : dot y (rowPay (readBoard z) u) - dot y (rowPay (readBoard z) x)=dot y v := by
    simp [dot,v,rowPay,mul_sub,Finset.sum_sub_distrib]
  have c : dot y v ≤ length₂ y*length₂ v := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y v
  have h := (mul_le_mul_of_nonneg_right hy (sqrt_nonneg (energy v))).trans_eq (one_mul _)
  have h' := (c.trans h).trans ((row_len z (u-x)).trans (mul_le_mul_of_nonneg_left close (norm_nonneg _)))
  linarith

private theorem score_le {N : ℕ} (hn : 0<N) {S : Set (Fin N → ℝ)} (sh : S.Nonempty)
    (unit : ∀ x∈S, energy x=1) {ρ L : ℝ} (hL : 0<L) (G : RawGrid N S ρ L)
    (z : Flat N N) {D : ℝ} (hD : 0<D) :
    (G.score z-‖operator z‖*ρ)/(L/sqrt N) - ‖operator z‖^2/D ≤
      worstLoss S D (readBoard z) := by
  have hp : 0<L/sqrt N := div_pos hL (sqrt_pos.mpr (by exact_mod_cast hn))
  apply le_csInf (sh.image _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := G.near x hx
  let f := fun j => dot (G.y j) (rowPay (readBoard z) (G.w i))
  obtain ⟨j,_,att⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  have sel : G.score z ≤ dot (G.y j) (rowPay (readBoard z) (G.w i)) :=
    (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq att
  have approx := sel.trans (form_diff z (G.y j) (G.w i) x (G.y_len j) hi)
  have len : length₂ (rowPay (readBoard z) x) ≤ ‖operator z‖ := by
    simpa only [length₂,unit x hx,sqrt_one,mul_one] using row_len z x
  have sq := pow_le_pow_left₀ (sqrt_nonneg (energy (rowPay (readBoard z) x))) len 2
  rw [Real.sq_sqrt (energy_nonneg _)] at sq
  have cost := score_to_loss (rowPay (readBoard z) x) (G.y j) hp hD (G.y_cap j)
  exact (sub_le_sub (div_le_div_of_nonneg_right (by linarith only [approx]) hp.le)
    (div_le_div_of_nonneg_right sq hD.le)).trans cost

private theorem loss_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (S : Set (Fin N → ℝ)) (sh : S.Nonempty) {D : ℝ} (hD : 0≤D) :
    Integrable (fun z : Flat N N => worstLoss S D (readBoard z)) (law μ N N) := by
  have hm : Measurable (readBoard (R := Fin N) (C := Fin N)) := by unfold readBoard; fun_prop
  apply (integrable_const ((N:ℝ)*D)).mono' ((BoundedDifferences.worstLoss_measurable S hD).comp hm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  have nn : ∀ t ∈ lossSum D (readBoard z) '' S, 0≤t := by
    rintro _ ⟨x,_,rfl⟩; exact sum_nonneg fun _ _ => le_min hD (le_max_right _ _)
  rw [Real.norm_eq_abs]
  change |sInf (lossSum D (readBoard z) '' S)| ≤ _
  rw [abs_of_nonneg (le_csInf (sh.image _) nn)]
  obtain ⟨x,hx⟩ := sh
  apply (csInf_le (show BddBelow (lossSum D (readBoard z) '' S) from ⟨0,nn⟩) ⟨x,hx,rfl⟩).trans
  simpa using sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ => min_le_left D (max (rowPay (readBoard z) x i) 0))

theorem lift_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hn : 0<N)
    {S : Set (Fin N → ℝ)} (sh : S.Nonempty) (unit : ∀ x∈S, energy x=1)
    {ρ L m D : ℝ} (hL : 0<L) (hm : 0<m) (hD : 0<D) (G : RawGrid N S ρ L)
    (h : m*sqrt N ≤ ∫ z, G.score z ∂law μ N N)
    (i1 : Integrable (fun z => ‖operator z‖) (law μ N N))
    (i2 : Integrable (fun z => ‖operator z‖^2) (law μ N N)) :
    ((∫ z, G.score z ∂law μ N N)-(∫ z, ‖operator z‖ ∂law μ N N)*ρ)/(L/sqrt N)
      -(∫ z, ‖operator z‖^2 ∂law μ N N)/D ≤
    ∫ z, worstLoss S D (readBoard z) ∂law μ N N := by
  have ig : Integrable G.score (law μ N N) := by
    by_contra ni
    rw [integral_undef ni] at h
    exact (not_le_of_gt (mul_pos hm (sqrt_pos.mpr (by exact_mod_cast hn)))) h
  have hb := integral_mono (((ig.sub (i1.mul_const ρ)).div_const _).sub (i2.div_const D))
    (loss_integrable μ S sh hD.le) (score_le hn sh unit hL G · hD)
  have hF : Integrable (fun z => (G.score z-‖operator z‖*ρ)/(L/sqrt N)) (law μ N N) :=
    (ig.sub (i1.mul_const ρ)).div_const _
  rw [←integral_mul_const,←integral_sub ig (i1.mul_const ρ),←integral_div,←integral_div,
    ←integral_sub hF (i2.div_const D)]
  exact hb

theorem small_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hn : 0<N)
    (S : Set (Fin N → ℝ)) (b D : ℝ) (hb : 0<b) (hD : 0<D) (sh : S.Nonempty)
    (hmean : (N:ℝ)*(b+b) ≤ ∫ z, worstLoss S D (readBoard z) ∂law μ N N) :
    (law μ N N).real {z | ∃ x∈S, ∀ i, rowPay (readBoard z) x i ≤ b} ≤ exp (-(N:ℝ)*b^2/(2*D^2)) := by
  let P := law μ N N
  let Q := iidColumns μ N
  have mp : MeasurePreserving (@readBoard (Fin N) (Fin N)) P Q :=
    MeasurePreserving.symm _ (iidColumns_flatten μ N)
  have hfm := BoundedDifferences.worstLoss_measurable (I := Fin N) S hD.le
  have mean : (N:ℝ)*(b+b) ≤ ∫ A, worstLoss S D A ∂Q := by
    rw [←mp.map_eq,integral_map mp.measurable.aemeasurable hfm.aestronglyMeasurable]
    exact hmean
  let U : Set (Fin N → Fin N → ℝ) := {A | worstLoss S D A ≤ (N:ℝ)*b}
  have Umeas : MeasurableSet U := measurableSet_le hfm measurable_const
  have sub : {z | ∃ x∈S, ∀ i, rowPay (readBoard z) x i ≤ b} ⊆ readBoard ⁻¹' U := by
    rintro z ⟨x,hx,win⟩
    have lo : BddBelow (lossSum D (readBoard z) '' S) := by
      refine ⟨0,?_⟩
      rintro _ ⟨x,_,rfl⟩
      exact sum_nonneg fun _ _ => le_min hD.le (le_max_right _ _)
    have up := csInf_le lo (show lossSum D (readBoard z) x ∈ _ from
      ⟨x,hx,rfl⟩)
    apply up.trans
    calc
      _ ≤ ∑ _ : Fin N, b := sum_le_sum fun i _ => (min_le_right ..).trans (max_le (win i) hb.le)
      _ = _ := by simp
  have e := measureReal_mono (μ := P) sub
  rw [Measure.real,Measure.real,mp.measure_preimage Umeas.nullMeasurableSet] at e
  exact e.trans (BoundedDifferences.worstLoss_lower_tail (Measure.pi fun _ : Fin N => μ)
    hn S sh D b b hD hb.le mean)

/-- Before applying bounded differences, the clipped worst loss has a uniform
linear mean lower bound. Its margin depends only on m and L. -/
theorem subset_gain_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : 0<v)
    (sg : HasSubgaussianMGF id v μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (m L : ℝ) (hm : 0<m) (hL : 0<L) :
    ∃ D>0, ∃ ρ>0, ∀ (N : ℕ) (_ : 0<N) (S : Set (Fin N → ℝ)), S.Nonempty →
      (∀ x∈S, energy x=1) → ∀ G : RawGrid N S ρ L,
        m*sqrt N ≤ ∫ z, G.score z ∂law μ N N →
        (N:ℝ)*(m/(2*L)) ≤ ∫ z, worstLoss S D (readBoard z) ∂law μ N N := by
  obtain ⟨C,hC,spec⟩ := spectral_moments μ hv sg h₂
  let b := m/(4*L)
  let D := 4*C*L/m
  let ρ := m/(4*sqrt C)
  have hD : 0<D := by dsimp [D]; positivity
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  refine ⟨D,hD,ρ,hρ,?_⟩
  intro N npos S sh unit G margin
  let P := law μ N N
  have hN : 0<(N:ℝ) := by exact_mod_cast npos
  have hn : 0<sqrt N := sqrt_pos.mpr hN
  obtain ⟨i2,h2,i1,h1⟩ := spec N npos
  have bound := lift_expectation μ npos sh unit hL hm hD G margin i1 i2
  have f1 : (∫ z, ‖operator z‖ ∂P)*ρ ≤ (m/4)*sqrt N := by
    apply (mul_le_mul_of_nonneg_right h1 hρ.le).trans_eq
    dsimp [ρ]; field_simp [hn.ne', (sqrt_pos.mpr hC).ne']; ring
  have f2 : (∫ z, ‖operator z‖^2 ∂P)/D ≤ (N:ℝ)*b := by
    apply (div_le_div_of_nonneg_right h2 hD.le).trans_eq
    dsimp [b,D]; field_simp; ring
  have f3 : (N:ℝ)*(b+b)+(N:ℝ)*b ≤
      ((∫ z, G.score z ∂P)-(∫ z, ‖operator z‖ ∂P)*ρ)/(L/sqrt N) := by
    apply (le_div_iff₀ (div_pos hL hn)).mpr
    change m*sqrt N ≤ ∫ z, G.score z ∂P at margin
    have algebra : ((N:ℝ)*(b+b)+(N:ℝ)*b)*(L/sqrt N) = (3*m/4)*sqrt N := by
      calc
        _ = 3*m/4*((N:ℝ)/sqrt N) := by
          dsimp [b]; field_simp [hn.ne',hL.ne']; ring_nf; rw [sq_sqrt hN.le]; ring
        _ = _ := by rw [show (N:ℝ)/sqrt N=sqrt N from
                      (div_eq_iff hn.ne').mpr (by rw [←sq,sq_sqrt hN.le])]
    rw [algebra]
    linarith only [f1,margin]
  have md := (show (N:ℝ)*(b+b) ≤ _ by linarith only [f2,f3]).trans bound
  refine le_trans ?_ md
  dsimp [b]; apply le_of_eq; ring

/-- A fixed gain on an arbitrary set of unit directions gives a row-loss
exclusion rate uniform over every such set and every positive dimension. -/
theorem subset_gain_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : 0<v)
    (sg : HasSubgaussianMGF id v μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (m L : ℝ) (hm : 0<m) (hL : 0<L) :
    ∃ b>0, ∃ c>0, ∃ ρ>0, ∀ N : ℕ, 0<N → ∀ S : Set (Fin N → ℝ),
      (∀ x∈S, energy x=1) → (S.Nonempty → ∃ G : RawGrid N S ρ L,
        m*sqrt N ≤ ∫ z, G.score z ∂law μ N N) →
      (law μ N N).real {z | ∃ x∈S, ∀ i, rowPay (readBoard z) x i≤b} ≤ exp (-c*N) := by
  obtain ⟨D,hD,ρ,hρ,mean⟩ := subset_gain_mean μ hv sg h₂ m L hm hL
  let b := m/(4*L)
  have hb : 0<b := by dsimp [b]; positivity
  refine ⟨b,hb,b^2/(2*D^2),by positivity,ρ,hρ,?_⟩
  intro N npos S unit grid
  by_cases sh : S.Nonempty
  · obtain ⟨G,g⟩ := grid sh
    have M := mean N npos S sh unit G g
    have eb : b+b = m/(2*L) := by dsimp [b]; ring
    rw [←eb] at M
    exact (small_prob μ npos _ b D hb hD sh M).trans_eq (by congr 1; ring)
  · have e : {z : Flat N N | ∃ x∈S, ∀ i, rowPay (readBoard z) x i≤b}=∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,x,hx,_⟩ => sh ⟨x,hx⟩)
    rw [e,measureReal_empty]; exact (exp_pos _).le

/-- A simultaneous lower bound on the expected finite minimax margin gives
exponential near-feasibility exclusion for a square iid subgaussian matrix. -/
theorem of_gain (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : 0<v)
    (sg : HasSubgaussianMGF id v μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (base : gain μ) : FeasibleShape.exclusion μ := by
  intro η hη
  obtain ⟨m,hm,L,hL,grid⟩ := base η hη
  obtain ⟨b,hb,c,hc,ρ,hρ,B⟩ := subset_gain_bound μ hv sg h₂ m L hm hL
  refine ⟨b,hb,c,hc,1,zero_lt_one,?_⟩
  filter_upwards [grid ρ hρ] with n hg
  have sub : FeasibleShape.bad n η b ⊆ {z | ∃ x∈directions n η, ∀ i, rowPay (readBoard z) x i≤b} :=
    fun _ ⟨x,px,ex,bx,hx⟩ => ⟨x,⟨px,ex,bx⟩,hx⟩
  simpa using (measureReal_mono sub).trans
    (B (n+1) (Nat.succ_pos _) _ (fun _ hx => hx.2.1) hg)

end GameUniqueness.GaussianExclusion
