import MatrixGames.EquilibriumCertificates.CommonAnswerRadius
import MatrixGames.EquilibriumCertificates.SharpDesignTime

/-! # A finite cover by Gaussian alternatives

The empirical design may be on the boundary of the allocation simplex, and
the realized good answer may have a zero margin. A contradiction argument
regularizes the design before projecting onto each unilateral halfspace.
Strict failure and a strict information bound produce an open cover of the
joint compact set of valid answers and allocations. -/

namespace GameUniqueness.EquilibriumCertificates.SharpAlternatives
open _root_.EquilibriumCertificates AdaptiveExperiment BlockContrast Set Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
variable {n m : ℕ}

def info (A B : Fin n → Fin m → ℝ) (w : Cell n m → ℝ) (η : ℝ) :=
  gaussianInformation w (Function.uncurry A) (Function.uncurry B) η

private theorem projection_bound {I : Type*} [Fintype I] (w A D : I → ℝ)
    (η ε z : ℝ) (hw : ∀ i, 0<w i) (hd : ∃ i,D i≠0) (hη : 0<η) (hz : 0<z)
    (good : deviationGain D A≤ε)
    (no : ∀ B, ε<deviationGain D B → 1/z≤gaussianInformation w A B η) :
    0<ε-deviationGain D A ∧
      designVariance w (fun i => (1/(ε-deviationGain D A))*D i) ≤ z/(2*η^2) := by
  let V := designVariance w D
  let s := ε-deviationGain D A
  have vp : 0<V := designVariance_pos hw hd
  have sp0 : 0≤s := sub_nonneg.mpr good
  have bound : 1/z≤s^2/(2*η^2*V) := by
    have hc : Continuous (fun u : ℝ => (s+u)^2/(2*η^2*V)) := by fun_prop
    have limit : Tendsto (fun u : ℝ => (s+u)^2/(2*η^2*V)) (𝓝[>] (0:ℝ)) (𝓝 (s^2/(2*η^2*V))) := by
      simpa only [ContinuousWithinAt,add_zero] using hc.continuousAt.continuousWithinAt (s:=Ioi 0) (x:=0)
    apply ge_of_tendsto limit
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with u hu
    obtain ⟨B,g,c⟩ := weightedNormal_at_gain w A D η ε u hw hd
    exact (no B (g ▸ lt_add_of_pos_right _ hu)).trans_eq c
  have algebra : 2*η^2*V ≤ z*s^2 := by
    have h := (div_le_div_iff₀ hz (show 0<2*η^2*V by positivity)).mp bound
    linarith
  have sp : 0<s := lt_of_le_of_ne sp0 (fun eq => by
    rw [←eq] at algebra; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at algebra
    exact (not_le_of_gt (by positivity : 0<2*η^2*V)) algebra)
  refine ⟨sp,?_⟩
  have eq : designVariance w (fun i => (1/s)*D i)=V/s^2 := by
    unfold V designVariance
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq]
  apply (div_le_div_iff₀ (sq_pos_of_pos sp) (by positivity)).mpr
  linarith

private theorem positive_design {A : Fin n → Fin m → ℝ} {ε η z : ℝ} [NeZero n] [NeZero m]
    (x : Answer n m) (good : Good A ε x.1 x.2) (w : Cell n m → ℝ) (hw : ∀ i, 0<w i)
    (hs : ∑ i,w i=1) (hη : 0<η) (hz : 0<z) (no : ∀ B, ¬Good B ε x.1 x.2 → 1/z ≤ info A B w η) :
    designCharacteristic A ε η ≤ ENNReal.ofReal z := by
  have row (i : Fin n) (hi : x.1 i<1) :
      0<rowSlack A ε x.1 x.2 i ∧
        designVariance w (fun a => (1/rowSlack A ε x.1 x.2 i)*rowDeviation x.1 x.2 i a) ≤ z/(2*η^2) := by
    let D := rowDeviation x.1 x.2 i
    have hd : ∃ a,D a≠0 := by
      by_contra! zer
      have hn : (∑ a,|D a|)=2*(1-x.1 i) := rowDeviation_l1 good.1 good.2.1 i
      simp [zer] at hn; linarith
    have proj := projection_bound w (Function.uncurry A) D η ε z hw hd hη hz
      ((rowDeviation_gain ..).trans_le (good.2.2.1 i)) (fun b large => no (Function.curry b)
        (fun valid => (not_le_of_gt large) ((rowDeviation_gain ..).trans_le (valid.2.2.1 i))))
    have eq : ε-deviationGain D (Function.uncurry A)=rowSlack A ε x.1 x.2 i := by
      rw [show deviationGain D _ = _ from rowDeviation_gain x.1 x.2 A i]; unfold rowSlack; ring
    rwa [eq] at proj
  have col (j : Fin m) (hj : x.2 j<1) :
      0<colSlack A ε x.1 x.2 j ∧
        designVariance w (fun a => (1/colSlack A ε x.1 x.2 j)*colDeviation x.1 x.2 j a) ≤ z/(2*η^2) := by
    let D := colDeviation x.1 x.2 j
    have hd : ∃ a,D a≠0 := by
      by_contra! zer
      have hn : (∑ a,|D a|)=2*(1-x.2 j) := colDeviation_l1 good.1 good.2.1 j
      simp [zer] at hn; linarith
    have proj := projection_bound w (Function.uncurry A) D η ε z hw hd hη hz
      ((colDeviation_gain ..).trans_le (good.2.2.2 j)) (fun b large => no (Function.curry b)
        (fun valid => (not_le_of_gt large) ((colDeviation_gain ..).trans_le (valid.2.2.2 j))))
    have eq : ε-deviationGain D (Function.uncurry A)=colSlack A ε x.1 x.2 j := by
      rw [show deviationGain D _ = _ from colDeviation_gain x.1 x.2 A j]; unfold colSlack; ring
    rwa [eq] at proj
  let y : StrictAnswer A ε := ⟨x.1,x.2,good.1,good.2.1,fun i hi => (row i hi).1,fun j hj => (col j hj).1⟩
  have achieve : z/(2*η^2) ∈ achievableBounds (normalizedDeviation y) := by
    refine ⟨w,hw,hs,?_⟩
    intro k
    cases k with
    | inl i =>
      by_cases hi : x.1 i<1
      · change designVariance w (fun a => rowScale y i * rowDeviation x.1 x.2 i a) ≤ _
        simpa only [rowScale,y,if_pos hi] using (row i hi).2
      · simp [normalizedDeviation,rowScale,y,hi,designVariance]; positivity
    | inr j =>
      by_cases hj : x.2 j<1
      · change designVariance w (fun a => colScale y j * colDeviation x.1 x.2 j a) ≤ _
        simpa only [colScale,y,if_pos hj] using (col j hj).2
      · simp [normalizedDeviation,colScale,y,hj,designVariance]; positivity
  have bb : BddBelow (achievableBounds (normalizedDeviation y)) := by
    refine ⟨0,?_⟩
    rintro a ⟨w,hw,_,bt⟩
    exact (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le).trans (bt (.inl 0))
  apply (iInf_le _ y).trans
  unfold fixedDesignTime
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (csInf_le bb achieve) (by positivity : 0≤2*η^2)).trans_eq
  field_simp

theorem cheap_alternative [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ)
    {ε η g z : ℝ} (hη : 0<η) (hg : 0<g) (hgz : g<z) (hchar : ENNReal.ofReal z<designCharacteristic A ε η)
    (x : Answer n m) (good : Good A ε x.1 x.2) (w : Cell n m → ℝ) (hw : IsStrategy w) :
    ∃ B, ¬Good B ε x.1 x.2 ∧ info A B w η<1/g := by
  classical
  by_contra! no
  let ρ := g/z
  have hz := hg.trans hgz
  have rp : 0<ρ := div_pos hg hz
  have rlt : ρ<1 := (div_lt_one hz).mpr hgz
  let K : ℝ := Fintype.card (Cell n m)
  have kp : 0<K := by unfold K; exact_mod_cast Fintype.card_pos (α:=Cell n m)
  let v (i : Cell n m) := ρ*w i + (1-ρ)/K
  have pos (i) : 0<v i := add_pos_of_nonneg_of_pos (mul_nonneg rp.le (hw.1 i)) (div_pos (sub_pos.mpr rlt) kp)
  have sum : ∑ i,v i=1 := by
    simp only [v,Finset.sum_add_distrib,←Finset.mul_sum,hw.2,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change ρ+K*((1-ρ)/K)=1
    field_simp
  apply not_le_of_gt hchar
  apply positive_design x good v pos sum hη hz
  intro B bad
  have low := no B bad
  have vs : ∀ i, ρ*w i≤v i := fun _ => le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr rlt.le) kp.le)
  have bound : ρ*info A B w η ≤ info A B v η := by
    unfold info gaussianInformation displacementEnergy
    rw [←mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (vs i) (sq_nonneg _)
  have eq : ρ*(1/g)=1/z := by dsimp [ρ]; field_simp; ring
  exact eq ▸ (mul_le_mul_of_nonneg_left low rp.le).trans bound

private theorem closed_constraints (B : Fin n → Fin m → ℝ) (ε : ℝ) :
    IsClosed {x : Answer n m |
      (∀ i,rowPay B x.2 i-baseline B x.1 x.2≤ε) ∧
      (∀ j,baseline B x.1 x.2-colPay B x.1 j≤ε)} := by
  simp only [setOf_and,setOf_forall]
  apply IsClosed.inter <;> apply isClosed_iInter <;> intro i <;> apply isClosed_le <;>
    dsimp only [baseline,rowPay,colPay] <;> fun_prop

private theorem good_set (B : Fin n → Fin m → ℝ) (ε : ℝ) :
    {x : Answer n m | Good B ε x.1 x.2} =
      (stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin m)) ∩
      {x | (∀ i,rowPay B x.2 i-baseline B x.1 x.2≤ε) ∧
        (∀ j,baseline B x.1 x.2-colPay B x.1 j≤ε)} := by
  ext x
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

private theorem compact_good (B : Fin n → Fin m → ℝ) (ε : ℝ) :
    IsCompact {x : Answer n m | Good B ε x.1 x.2} := by
  rw [good_set]
  exact ((isCompact_stdSimplex _).prod (isCompact_stdSimplex _)).inter_right (closed_constraints B ε)

/-- One finite menu suffices for every valid output (including boundary
answers) and every empirical allocation (including unsampled cells). -/
theorem finite_alternative_cover [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ)
    {ε η g z : ℝ} (hη : 0<η) (hg : 0<g) (hgz : g<z) (hchar : ENNReal.ofReal z<designCharacteristic A ε η) :
    ∃ S : Finset (Fin n → Fin m → ℝ), ∀ x : Answer n m, Good A ε x.1 x.2 →
      ∀ w : Cell n m → ℝ, IsStrategy w → ∃ B∈S, ¬Good B ε x.1 x.2 ∧ info A B w η<1/g := by
  classical
  let U (B : Fin n → Fin m → ℝ) := {y : Answer n m × (Cell n m → ℝ) |
    ¬Good B ε y.1.1 y.1.2 ∧ info A B y.2 η<1/g}
  have op (B : Fin n → Fin m → ℝ) : IsOpen (U B) := by
    have a := ((compact_good B ε).isClosed.preimage (continuous_fst (X:=Answer n m) (Y:=Cell n m → ℝ))).isOpen_compl
    have b : IsOpen {y : Answer n m × (Cell n m → ℝ) | info A B y.2 η<1/g} := by
      apply isOpen_lt _ continuous_const
      unfold info gaussianInformation displacementEnergy
      fun_prop
    exact a.inter b
  let K := {x : Answer n m | Good A ε x.1 x.2} ×ˢ stdSimplex ℝ (Cell n m)
  have compact : IsCompact K := (compact_good A ε).prod (isCompact_stdSimplex (Cell n m))
  have cover : K⊆⋃ B,U B := by
    intro y hy
    obtain ⟨B,invalid,cheap⟩ := cheap_alternative A hη hg hgz hchar y.1 hy.1 y.2 hy.2
    exact mem_iUnion.mpr ⟨B,invalid,cheap⟩
  obtain ⟨S,hs⟩ := compact.elim_finite_subcover U op cover
  refine ⟨S,?_⟩
  intro x gx w hw
  obtain ⟨B,b⟩ := mem_iUnion.mp (hs (show (x,w)∈K from ⟨gx,hw⟩))
  obtain ⟨mem,done⟩ := mem_iUnion.mp b
  exact ⟨B,mem,done⟩

end
end GameUniqueness.EquilibriumCertificates.SharpAlternatives
