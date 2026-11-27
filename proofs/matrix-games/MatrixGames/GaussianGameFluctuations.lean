import MatrixGames.GaussianMinimaxExclusion
import MatrixGames.GordonScalarRemoval
import MatrixGames.GameFluctuations
import MatrixGames.SubgaussianPayoffBounds
import MatrixGames.GaussianAuxiliaryGain


namespace GameUniqueness.GaussianGameLimit
open MeasureTheory ProbabilityTheory Filter Real Set Finset Residual GaussianCopy GaussianBridge
  GaussianExclusion ActualSupport ActualDeletion SmoothMinimax SubgaussianBoard
open scoped BigOperators Topology NNReal

private theorem sub_comm {N : ℕ} (x v : Fin N → ℝ) : length₂ (x-v)=length₂ (v-x) := by
  simp only [length₂,energy,Pi.sub_apply]
  congr 1; exact Finset.sum_congr rfl (fun k _ => sub_sq_comm _ _)

/-- Internal nets in ordinary coordinate notation and the Euclidean length used
by the geometry and minimax arguments. -/
theorem coordinate_net {N : ℕ} (S : Set (Fin N → ℝ)) (unit : ∀ x∈S, length₂ x≤1)
    {r : ℝ} (hr : 0<r) : ∃ T : Finset (Fin N → ℝ), (↑T : Set _)⊆S ∧
      (T.card:ℝ)≤((1+r/2)/(r/2))^N ∧ ∀ x∈S, ∃ v∈T, length₂ (x-v)≤r := by
  classical
  let e := WithLp.equiv 2 (Fin N → ℝ)
  let U : Set (E N) := e ⁻¹' S
  have hs (x : E N) (hx : x∈U) : ‖x‖≤1 := (len_norm x).le.trans (unit (e x) hx)
  obtain ⟨V,sub,num,near⟩ := DirectionNet.internal U hs hr
  refine ⟨V.map e.toEmbedding,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    exact sub hv
  · simpa [E] using num
  · intro x hx
    obtain ⟨v,hv,close⟩ := near (e.symm x) hx
    refine ⟨e v,Finset.mem_map_of_mem _ hv,?_⟩
    rw [dist_eq_norm,len_norm] at close
    exact close.le

private def dualSet (N : ℕ) (L : ℝ) : Set (Fin N → ℝ) :=
  {y | energy y≤1 ∧ ∀ k, 0≤y k ∧ y k≤L/sqrt N}

theorem subset_grids {N : ℕ} {L ρ r : ℝ} (hL : 0<L) (hρ : 0<ρ) (hr : 0<r)
    (S : Set (Fin N → ℝ)) (sh : S.Nonempty) (unit : ∀ x∈S, energy x=1) :
    ∃ G : RawGrid N S ρ L,
      ((Fintype.card G.I:ℝ)≤((1+ρ/2)/(ρ/2))^N ∧ (Fintype.card G.J:ℝ)≤((1+r/2)/(r/2))^N+1) ∧
      (∀ i, G.w i∈S) ∧ (∀ j, energy (G.y j)≤1) ∧ (∃ j, G.y j=0) ∧
      ∀ v : Fin N → ℝ, energy v=1 → (∀ k, 0≤v k ∧ v k≤L/sqrt N) →
        ∃ j, length₂ (v-G.y j)≤r := by
  classical
  let U := dualSet N L
  have len (x : Fin N → ℝ) (h : energy x≤1) : length₂ x≤1 := by
    simpa only [length₂,sqrt_one] using sqrt_le_sqrt h
  obtain ⟨W,wm,wc,wn⟩ := coordinate_net S (fun x hx => len x (unit x hx).le) hρ
  obtain ⟨Y,ym,yc,yn⟩ := coordinate_net U (fun x hx => len x hx.1) hr
  let T := insert (0 : Fin N → ℝ) Y
  have tmem (y : T) : (y : Fin N → ℝ)∈U := by
    rcases Finset.mem_insert.mp y.2 with h|h
    · rw [h]; refine ⟨by simp [energy],fun k => ⟨by simp,by simp; positivity⟩⟩
    · exact ym h
  obtain ⟨x,hx⟩ := sh
  obtain ⟨i,hi,_⟩ := wn x hx
  letI : Nonempty W := ⟨⟨i,hi⟩⟩
  let j0 : T := ⟨0,Finset.mem_insert_self ..⟩
  letI : Nonempty T := ⟨j0⟩
  let G : RawGrid N S ρ L := {
    I := W, J := T, rows := inferInstance, cols := inferInstance, rows_ne := inferInstance, cols_ne := inferInstance
    w := fun x => x.val, y := fun y => y.val
    w_unit := fun i => unit _ (wm i.2)
    y_len := fun j => len _ (tmem j).1
    y_cap := fun j => (tmem j).2
    near := fun x hx => by
      obtain ⟨v,hv,hd⟩ := wn x hx
      exact ⟨⟨v,hv⟩,by rwa [sub_comm]⟩ }
  have tc : (T.card:ℝ) ≤ ((1+r/2)/(r/2))^N+1 := by
    have bd := Finset.card_insert_le (0 : Fin N → ℝ) Y
    exact (show (T.card:ℝ)≤Y.card+1 by exact_mod_cast bd).trans (add_le_add_right yc 1)
  refine ⟨G,⟨by simpa [G] using wc,by simpa [G] using tc⟩,fun i => wm i.2,fun j => (tmem j).1,⟨j0,rfl⟩,?_⟩
  intro v hv cap
  obtain ⟨j,hj,hd⟩ := yn v ⟨hv.le,cap⟩
  exact ⟨⟨j,Finset.mem_insert_of_mem hj⟩,hd⟩

def AuxiliaryMargin := ∀ {ε : ℝ}, 0<ε → ε≤2 →
  ∃ L ρ m : ℝ, 0<L ∧ 0<ρ ∧ 0<m ∧ ∀ᶠ n : ℕ in atTop,
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (w : I → Fin (n+1) → ℝ) (y : J → Fin (n+1) → ℝ),
    (∀ i, (∀ k, 0≤w i k) ∧ energy (w i)=1 ∧ separated n ε (w i)) →
    (∀ j, energy (y j)≤1) → (∃ j, y j=0) →
    (∀ v : Fin (n+1) → ℝ, energy v=1 → (∀ k, 0≤v k ∧ v k≤L/sqrt (n+1:ℕ)) →
      ∃ j, length₂ (v-y j)≤ρ) →
    m*sqrt (n+1:ℕ) ≤ ∫ z,
      finiteMinMax (fun i j => dot (y j) (fun k => z (Sum.inl k)) +
        length₂ (y j)*dot (fun k => z (Sum.inr k)) (w i)) ∂board (Fin (n+1)⊕Fin (n+1))

theorem gaussian_gain_of_auxiliary (aux : AuxiliaryMargin) : gain γ := by
  intro η hη
  let ε := min η 2
  have he : 0<ε := lt_min hη (by norm_num)
  have he' : ε≤2 := min_le_right .. 
  obtain ⟨L,r,m,hL,hr,hm,main⟩ := aux he he'
  refine ⟨m/2,half_pos hm,L,hL,?_⟩
  intro ρ hρ
  have grow' : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have grow := grow'.const_mul_atTop (half_pos hm)
  filter_upwards [main,grow.eventually_ge_atTop GordonGame.gaussianScalarCost] with n hb hc
  intro sh
  obtain ⟨G,_,wg,ys,y0,net⟩ := subset_grids hL hρ hr _ sh (fun _ hx => hx.2.1)
  refine ⟨G,?_⟩
  have ws (i : G.I) : (∀ k, 0≤G.w i k) ∧ energy (G.w i)=1 ∧ separated n ε (G.w i) :=
    ⟨(wg i).1,G.w_unit i,fun Q inst p q =>
      (pow_le_pow_left₀ he.le (min_le_left ..) 2).trans ((wg i).2.2 Q inst p q)⟩
  have A := hb G.I G.J G.w G.y ws ys y0 net
  have B := GordonGame.matrix_without_scalar G.w G.y (fun _ _ => (0:ℝ)) (fun i => by
    simp only [length₂,G.w_unit,sqrt_one,le_refl]) G.y_len
  let P := board (Fin (n+1)⊕Fin (n+1))
  let F := fun (z : (Fin (n+1)⊕Fin (n+1))→ℝ) i j =>
    dot (G.y j) (fun k => z (Sum.inl k)) + length₂ (G.y j)*dot (fun k => z (Sum.inr k)) (G.w i)
  have hh (i : G.I) : length₂ (G.w i)=1 := by simp only [length₂,G.w_unit,sqrt_one]
  have haux (z : (Fin (n+1)⊕Fin (n+1)) → ℝ) (i : G.I) (j : G.J) :
      0+(∑ k, z (Sum.inl k)*(length₂ (G.w i)*G.y j k))+
        (∑ k, z (Sum.inr k)*(length₂ (G.y j)*G.w i k))=F z i j := by
    simp only [F,dot,hh,one_mul,zero_add,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have hraw (z : Flat (n+1) (n+1)) (i : G.I) (j : G.J) :
      0+∑ k, ∑ c, z (k,c)*(G.y j k*G.w i c) = dot (G.y j) (rowPay (readBoard z) (G.w i)) := by
    simp only [zero_add,dot,rowPay,readBoard,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intros; ring
  simp only [haux,hraw] at B
  change (∫ z, finiteMinMax (F z) ∂P) ≤ (∫ z, G.score z ∂law γ (n+1) (n+1))+GordonGame.gaussianScalarCost at B
  change m*sqrt (n+1:ℕ) ≤ ∫ z, finiteMinMax (F z) ∂P at A
  change GordonGame.gaussianScalarCost≤ m/2*sqrt (n+1:ℕ) at hc
  linarith
theorem exclusion_of_auxiliary (aux : AuxiliaryMargin) : FeasibleShape.exclusion γ :=
  of_gain γ (v := 1) zero_lt_one PayoffLaws.gaussian_proxy gaussian_second.1 (gaussian_gain_of_auxiliary aux)

/-- Exact variance normalization for an arbitrary nondegenerate centered Gaussian entry. -/
theorem centered_gaussian_of_exclusion (v : ℝ≥0) (hv : 0<v) (ex : FeasibleShape.exclusion γ) :
    GameFluctuations.Limits (gaussianReal 0 v) (sqrt v) := by
  let s := sqrt (v:ℝ)
  have hs : 0<s := sqrt_pos.mpr hv
  have eqv : (⟨s^2,sq_nonneg _⟩:ℝ≥0)=v := NNReal.eq (sq_sqrt v.property)
  have sc : γ.map (s * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,eqv]
  have pres : MeasurePreserving (s * ·) γ (gaussianReal 0 v) := ⟨measurable_const_mul _,sc⟩
  letI : NoAtoms (gaussianReal 0 v) := ⟨fun x => gaussianReal_absolutelyContinuous _ hv.ne' (measure_singleton x)⟩
  have sym : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) := by
    refine ⟨measurable_neg,?_⟩
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := v) (-1))
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) :=
    (pres.integrable_comp (by fun_prop)).mp
      (by simpa [Function.comp_def,mul_pow] using gaussian_second.1.const_mul (s^2))
  have sec : (∫ x : ℝ, x^2 ∂gaussianReal 0 v)=s^2 := by
    rw [←pres.map_eq,integral_map (f := fun x : ℝ => x^2) pres.measurable.aemeasurable
      ((measurable_id'.pow_const 2).aestronglyMeasurable)]
    simp only [mul_pow,integral_const_mul,gaussian_second.2,mul_one]
  exact GameFluctuations.of_exclusion _ sym hi s hs sec (by rw [PayoffLaws.atomMass_zero]; norm_num)
    (sc ▸ PayoffLaws.scale_exclusion γ s hs ex)

theorem gaussian_exclusion : FeasibleShape.exclusion γ :=
  exclusion_of_auxiliary (fun he he' => GaussianAuxiliaryGain.finite_gain he he')

/-- Original iid Gaussian boards: joint independent Gaussian fluctuations, the two
variance constants and every fixed positive absolute value moment. -/
theorem centered_gaussian (v : ℝ≥0) (hv : 0<v) : GameFluctuations.Limits (gaussianReal 0 v) (sqrt v) :=
  centered_gaussian_of_exclusion v hv gaussian_exclusion

end GameUniqueness.GaussianGameLimit
