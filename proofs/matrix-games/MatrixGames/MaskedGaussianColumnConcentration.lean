import MatrixGames.GaussianColumnConcentration

namespace GameUniqueness.GaussianMaskedColumn
open MeasureTheory ProbabilityTheory Real GaussianCopy Residual GaussianBridge GaussianColumnEvent Set Filter Finset
open scoped Topology BigOperators

def col {n : ℕ} (H : Finset (Fin (n+1))) (ε a t : ℝ) : Set (↥Hᶜ → ℝ) :=
  {h | ∀ x : Fin (n+1) → ℝ, (∀ j,0≤x j) → energy x=1 → separated n ε x →
    (a-t)*sqrt (n+1:ℕ) ≤ dot h (fun j : ↥Hᶜ => x j)}

theorem col_closed {n : ℕ} (H : Finset (Fin (n+1))) (ε a t : ℝ) : IsClosed (col H ε a t) := by
  have e : col H ε a t = ⋂ x : Fin (n+1) → ℝ, ⋂ (_ : ∀ j, 0≤x j), ⋂ (_ : energy x=1),
      ⋂ (_ : separated n ε x), {h | (a-t)*sqrt (n+1:ℕ) ≤ dot h (fun j : ↥Hᶜ => x j)} := by ext h; simp [col]
  rw [e]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter
    fun _ => isClosed_le continuous_const (by unfold dot; fun_prop)

theorem restrict_law {I : Type*} [Fintype I] (H : Finset I) :
    MeasurePreserving (fun w : I → ℝ => fun i : H => w i) (board I) (board H) := by
  have ind := (AuxiliaryRowEnergy.independent_coordinates (fun _ : I => γ)).precomp (g := (Subtype.val : H → I)) Subtype.val_injective
  have law := (iIndepFun_iff_map_fun_eq_pi_map (fun i : H => (measurable_pi_apply (i.val:I)).aemeasurable)).1 ind
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val),law.trans ?_⟩
  exact congrArg Measure.pi (funext fun i => (iid_coordinate γ i.val).map_eq)

theorem masked_column_prob {ε : ℝ} (he : 0<ε) (he' : ε≤2) :
    let k := sqrt (1/2); let t := k-k*ε^2/64; let a := k*ε^2/16
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Fin (n+1)), (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) →
    3/4 ≤ (board ↥Hᶜ).real (col H ε a t) := by
  classical
  intro k t a
  have C := constants he he'
  change 0<t ∧ t<k ∧ 0<a ∧ a<t at C
  let r := fun m : ℕ => ⌊(m:ℝ)^(4/5:ℝ)⌋₊
  have rate : Tendsto (fun m => (r m:ℝ)/m) atTop (𝓝 0) := by
    have z := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/5)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply squeeze_zero' (Eventually.of_forall (fun m => by positivity)) (g := fun m : ℕ => (m:ℝ)^(-(1/5):ℝ)) ?_ z
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have mp : 0<(m:ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ mp).2
    rw [←rpow_add_one mp.ne',show (-(1/5:ℝ))+1=4/5 by norm_num]
    exact Nat.floor_le (by positivity)
  have sample := all_masks_margin sampleLaw (fun i (w : ℕ → ℝ) => w i) sample_coordinate
    (fun _ _ hij => sample_indep.indepFun hij) r rate he he' (fun n => Fin (n+1))
  let E (n : ℕ) := ⋂ H : Finset (Fin (n+1)), ⋂ (_ : H.card≤r (n+1)),
    (fun g : Fin (n+1) → ℝ => fun j : ↥Hᶜ => g j) ⁻¹' col H ε a t
  have mE (n) : MeasurableSet (E n) := MeasurableSet.iInter fun H => MeasurableSet.iInter fun _ =>
    (col_closed H ε a t).measurableSet.preimage (restrict_law Hᶜ).measurable
  let head := fun n (w : ℕ → ℝ) (i : Fin (n+1)) => w i
  let F := fun n => (head n) ⁻¹' E n
  have ae : ∀ᵐ w ∂sampleLaw, ∀ᶠ n in atTop, w ∈ F n := by
    filter_upwards [sample] with w hw
    filter_upwards [hw] with n hn
    apply Set.mem_iInter.mpr; intro H
    apply Set.mem_iInter.mpr; intro size
    intro x hx hu bad
    let S := H.image fun i : Fin (n+1) => i.val
    have inc : S ⊆ Finset.range (n+1) := by
      intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact mem_range.mpr i.isLt
    let z := fun _ : Fin (n+1) => t
    have clipc : (fun i => Shape.clip t (z i)) = z := by funext i; simp [Shape.clip,z,C.1.le]
    have len : length₂ z = t*sqrt (n+1:ℕ) := by
      simp [length₂,energy,z,mul_comm]; rw [sqrt_mul (by positivity),sqrt_sq C.1.le]
    obtain ⟨y,unit,_,bound⟩ := hn S inc (card_image_le.trans size) x hx hu bad z t C.1.le (by rw [clipc,len])
    have yn : length₂ y=1 := by simp [length₂,unit]
    have dotb := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y z
    change dot y z ≤ length₂ y*length₂ z at dotb
    rw [yn,len,one_mul] at dotb
    rw [yn,one_mul] at bound
    have sc : dot (masked w S (n+1)) x = dot (fun j : ↥Hᶜ => w j.val.val) (fun j : ↥Hᶜ => x j) := by
      unfold dot
      rw [←Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun i : Fin (n+1) => w i.val*x i),
        ←Finset.sum_add_sum_compl H]
      have zz : (∑ i∈H, masked w S (n+1) i*x i)=0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp [masked,S,Finset.mem_image_of_mem Fin.val hi]
      rw [zz,zero_add]
      apply Finset.sum_congr rfl; intro i hi
      have h : i.val∉S := by
        intro eqn; obtain ⟨j,jm,jn⟩ := mem_image.mp eqn
        exact (mem_compl.mp hi) (Fin.val_injective jn ▸ jm)
      simp [masked,h]
    rw [sc] at bound
    change a*sqrt (n+1:ℕ) ≤ dot y z + dot (fun j : ↥Hᶜ => w j.val.val) (fun j => x j) at bound
    change (a-t)*sqrt (n+1:ℕ) ≤ dot (fun j : ↥Hᶜ => w j.val.val) _ 
    linarith
  have mF (n) : MeasurableSet (F n) := (mE n).preimage (sample_head (n+1)).measurable
  have lim := tendsto_integral_of_dominated_convergence (μ := sampleLaw)
    (F := fun n => (F n).indicator (fun _ => (1:ℝ))) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (fun n => (measurable_const.indicator (mF n)).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun w => by by_cases hw : w ∈ F n <;> simp [hw])
    (by filter_upwards [ae] with w hw; apply tendsto_const_nhds.congr'; filter_upwards [hw] with n hn; simp [hn])
  have eqn (n) : sampleLaw.real (F n)=(board (Fin (n+1))).real (E n) :=
    congrArg ENNReal.toReal ((sample_head (n+1)).measure_preimage (mE n).nullMeasurableSet)
  have li : Tendsto (fun n => (board (Fin (n+1))).real (E n)) atTop (𝓝 1) := by
    simpa only [integral_indicator_const _ (mF _),smul_eq_mul,mul_one,integral_const,measureReal_univ_eq_one,one_smul,eqn] using lim
  filter_upwards [li.eventually_const_le (by norm_num : (3:ℝ)/4<1)] with n hn
  intro H hH
  have sub : E n ⊆ (fun w : Fin (n+1) → ℝ => fun i : ↥Hᶜ => w i) ⁻¹' col H ε a t :=
    fun w hw => Set.mem_iInter.mp (Set.mem_iInter.mp hw H) (Nat.le_floor hH)
  exact hn.trans ((measureReal_mono sub).trans_eq (congrArg ENNReal.toReal
    ((restrict_law Hᶜ).measure_preimage (col_closed H ε a t).measurableSet.nullMeasurableSet)))
end GameUniqueness.GaussianMaskedColumn
