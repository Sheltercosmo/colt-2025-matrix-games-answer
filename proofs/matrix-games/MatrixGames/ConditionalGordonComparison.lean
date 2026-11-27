import MatrixGames.LightEntryReplacement
import MatrixGames.GordonScalarRemoval
import MatrixGames.GaussianMinimaxExclusion

/-! Conditional Gordon comparison after replacing only the light cells.
The heavy iid entries are common to the Gaussian auxiliary and the original game. -/
namespace GameUniqueness.HybridComparison
open MeasureTheory Real SmoothMinimax Residual GaussianCopy ActualDeletion ActualSupport
  GaussianExclusion GordonGame
open scoped BigOperators
noncomputable section

private def split {m n : ℕ} (H : Finset (Fin n)) (z : Flat m n) :
    (Fin m × ↥H → ℝ) × (Fin m × ↥Hᶜ → ℝ) :=
  (fun k => z (k.1,k.2.val), fun k => z (k.1,k.2.val))

private theorem split_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) (H : Finset (Fin n)) :
    MeasurePreserving (split (m := m) H) (law μ m n)
      ((LightReplacement.law (Fin m×↥H) μ).prod (LightReplacement.law (Fin m×↥Hᶜ) μ)) := by
  let e : (Fin m×↥H)⊕(Fin m×↥Hᶜ) ↪ Fin m×Fin n := {
    toFun := Sum.elim (fun k => (k.1,k.2.val)) (fun k => (k.1,k.2.val))
    inj' := by
      intro x y eq
      rcases x with ⟨i,x⟩|⟨i,x⟩ <;> rcases y with ⟨j,y⟩|⟨j,y⟩
      all_goals change (i,x.val)=(j,y.val) at eq
      all_goals obtain ⟨rfl,hxy⟩ := Prod.mk.inj eq
      · exact congrArg (fun c => Sum.inl (i,c)) (Subtype.ext hxy)
      · exact ((Finset.mem_compl.mp y.property) (hxy ▸ x.property)).elim
      · exact ((Finset.mem_compl.mp x.property) (hxy.symm ▸ y.property)).elim
      · exact congrArg (fun c => Sum.inr (i,c)) (Subtype.ext hxy) }
  exact (measurePreserving_sumPiEquivProdPi (fun _ : (Fin m×↥H)⊕(Fin m×↥Hᶜ) => μ)).comp
    (TieRates.iid_restrict μ e)

private theorem pair_coords {D E : Type*} [Fintype D] [Fintype E] (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    let P := (LightReplacement.law D μ).prod (LightReplacement.law E ν)
    (∀ k : D, Integrable (fun z : (D → ℝ) × (E → ℝ) => z.1 k) P) ∧
    (∀ k : E, Integrable (fun z : (D → ℝ) × (E → ℝ) => z.2 k) P) := by
  intro P
  have fst : MeasurePreserving Prod.fst P (LightReplacement.law D μ) := ⟨measurable_fst,by simp [P]⟩
  have snd : MeasurePreserving Prod.snd P (LightReplacement.law E ν) := ⟨measurable_snd,by simp [P]⟩
  exact ⟨fun k => (((iid_coordinate μ k).comp fst).integrable_comp measurable_id.aestronglyMeasurable).mpr hμ,
    fun k => (((iid_coordinate ν k).comp snd).integrable_comp measurable_id.aestronglyMeasurable).mpr hν⟩

theorem masked_comparison (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun t : ℝ => |t|^3) μ) (h₁ : (∫ t : ℝ, t ∂μ)=0) (h₂ : (∫ t : ℝ, t^2 ∂μ)=1)
    {N : ℕ} (hn : 0<N) (H : Finset (Fin N)) {B L ρ : ℝ} {S : Set (Fin N → ℝ)}
    (hB : 0<B) (hL : 0≤L) (G : RawGrid N S ρ L)
    (hw : ∀ i c, c∉H → |G.w i c|≤(N:ℝ)^(-2/5:ℝ)) :
    (∫ z : (Fin N × ↥H → ℝ) × (Fin N ⊕ ↥Hᶜ → ℝ), finiteMinMax (fun i j =>
      dot (G.y j) (fun r => length₂ (fun l : ↥Hᶜ => G.w i l)*z.2 (.inl r) +
        ∑ l : ↥H, z.1 (r,l)*G.w i l) +
      length₂ (G.y j)*dot (fun l : ↥Hᶜ => z.2 (.inr l)) (fun l : ↥Hᶜ => G.w i l))
        ∂(LightReplacement.law (Fin N × ↥H) μ).prod (board (Fin N ⊕ ↥Hᶜ))) ≤
    (∫ z, G.score z ∂law μ N N) + gaussianScalarCost +
    8*B^2*L^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂γ))*(N:ℝ)^(3/10:ℝ) +
    (log (Fintype.card G.I)+log (Fintype.card G.J))/(B*sqrt N) := by
  let R := Fin N
  let C := ↥Hᶜ
  let K := Fin N × ↥H
  let V := R × C
  let U := R ⊕ C
  let P := LightReplacement.law K μ
  let Q := LightReplacement.law V μ
  let W := fun (i : G.I) (c : C) => G.w i c
  let offset := fun (h : K → ℝ) (i : G.I) (j : G.J) => ∑ k, G.y j k.1*G.w i k.2*h k
  let X := fun (z : (K → ℝ) × (V → ℝ)) (i : G.I) (j : G.J) =>
    offset z.1 i j + ∑ k, G.y j k.1*W i k.2*z.2 k
  let F := fun (z : (K → ℝ) × (U → ℝ)) (i : G.I) (j : G.J) =>
    offset z.1 i j + (∑ r, z.2 (.inl r)*(length₂ (W i)*G.y j r)) + ∑ c, z.2 (.inr c)*(length₂ (G.y j)*W i c)
  have xM : Measurable X := by dsimp [X,offset]; fun_prop
  have fM : Measurable F := by dsimp [F,offset]; fun_prop
  have hμI := (lower_moments μ hμ).1
  have hgI : Integrable id γ := Gordon.gamma_three.integrable (by norm_num)
  have xx := pair_coords (D := K) (E := V) μ γ hμI hgI
  have ff := pair_coords (D := K) (E := U) μ γ hμI hgI
  have xI : Integrable (fun z => finiteMinMax (X z)) (P.prod (board V)) := by
    apply integrable_minmax _ _ xM
    intro i j
    exact (integrable_finset_sum _ fun k _ => (xx.1 k).const_mul _).add
      (integrable_finset_sum _ fun k _ => (xx.2 k).const_mul _)
  have fI : Integrable (fun z => finiteMinMax (F z)) (P.prod (board U)) := by
    apply integrable_minmax _ _ fM
    intro i j
    exact ((integrable_finset_sum _ fun k _ => (ff.1 k).const_mul _).add
      (integrable_finset_sum _ fun r _ => (ff.2 (.inl r)).mul_const _)).add
      (integrable_finset_sum _ fun c _ => (ff.2 (.inr c)).mul_const _)
  have hW (i : G.I) : length₂ (W i)≤1 := by
    apply (Real.sqrt_le_sqrt _).trans_eq Real.sqrt_one
    rw [←G.w_unit i]
    unfold energy
    rw [←Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun c => (G.w i c)^2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => sq_nonneg _)
  have point (h : K → ℝ) : (∫ g, finiteMinMax (F (h,g)) ∂board U) ≤
      (∫ z, finiteMinMax (X (h,z)) ∂board V)+gaussianScalarCost := by
    have q := matrix_without_scalar W G.y (offset h) hW G.y_len
    simpa only [X,F,V,R,Fintype.sum_prod_type,mul_comm (G.y _ _*W _ _)] using q
  have cond : (∫ z, finiteMinMax (F z) ∂P.prod (board U)) ≤
      (∫ z, finiteMinMax (X z) ∂P.prod (board V))+gaussianScalarCost := by
    rw [integral_prod _ fI,integral_prod _ xI]
    have hh := integral_mono fI.integral_prod_left (xI.integral_prod_left.add (integrable_const gaussianScalarCost)) point
    simpa only [Pi.add_apply,integral_add xI.integral_prod_left (integrable_const _),integral_const,
      measureReal_univ_eq_one,one_smul] using hh
  have ycap (j : G.J) (r : Fin N) : |G.y j r|≤L*(N:ℝ)^(-1/2:ℝ) := by
    rw [abs_of_nonneg (G.y_cap j r).1,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (Nat.cast_nonneg _),
      ←Real.sqrt_eq_rpow,←div_eq_mul_inv]
    exact (G.y_cap j r).2
  have replace := LightReplacement.full_board_minmax μ hμ h₁ h₂ hn (show N≤2*N by omega) H hB hL
    (fun (_ : G.I) (_ : G.J) => (0:ℝ)) G.y G.w ycap hw
  simp only [zero_add] at replace
  change |(∫ z, finiteMinMax (X z) ∂P.prod Q)-(∫ z, finiteMinMax (X z) ∂P.prod (board V))| ≤ _ at replace
  have actual : (∫ z, finiteMinMax (X z) ∂P.prod Q)=(∫ z, G.score z ∂law μ N N) := by
    have Hs := split_preserving μ N N H
    rw [←Hs.map_eq,integral_map (f := fun z => finiteMinMax (X z)) Hs.measurable.aemeasurable
      ((Gordon.minmax_continuous.measurable.comp xM).aestronglyMeasurable)]
    apply integral_congr_ae (.of_forall fun z => ?_)
    apply congrArg finiteMinMax
    funext i j
    simp only [X,offset,split,W,K,V,R,RawGrid.score,dot,rowPay,readBoard,Fintype.sum_prod_type,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [mul_assoc]
    rw [←Finset.sum_subtype H (fun _ => Iff.rfl) (fun c => G.y j r*(G.w i c*z (r,c))),
      ←Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun c => G.y j r*(G.w i c*z (r,c))),Finset.sum_add_sum_compl]
    apply Finset.sum_congr rfl; intro c _; ring
  have val (z : (K → ℝ) × (U → ℝ)) (i : G.I) (j : G.J) :
      dot (G.y j) (fun r => length₂ (fun l : C => G.w i l)*z.2 (.inl r) + ∑ l : ↥H, z.1 (r,l)*G.w i l) +
      length₂ (G.y j)*dot (fun l : C => z.2 (.inr l)) (fun l : C => G.w i l) = F z i j := by
    simp only [F,offset,dot,W,K,R,Finset.mul_sum,Fintype.sum_prod_type,mul_add,Finset.sum_add_distrib]
    rw [add_comm (∑ _ : Fin N, _) (∑ _ : Fin N, _)]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intro r _
      · apply Finset.sum_congr rfl; intro c _; ring
      · ring
    · apply Finset.sum_congr rfl; intro c _; ring
  rw [actual] at replace
  calc
    _ = (∫ z, finiteMinMax (F z) ∂P.prod (board U)) := by
      apply integral_congr_ae (.of_forall fun z => ?_)
      exact congrArg finiteMinMax (funext fun i => funext fun j => val z i j)
    _ ≤ _ := cond
    _ ≤ _ := by have := (abs_le.mp replace).1; linarith

end
end GameUniqueness.HybridComparison
