import MatrixGames.MaskedGaussianEmpiricalCoupling
import MatrixGames.IndependentGaussianReplication
import MatrixGames.AuxiliaryRowLaw
import Mathlib.Probability.ProductMeasure

namespace GameUniqueness.GaussianColumnEvent
open MeasureTheory ProbabilityTheory Real GaussianBridge GaussianCopy Residual Set Filter
open scoped Topology BigOperators NNReal

noncomputable abbrev sampleLaw := Measure.infinitePi fun _ : ℕ => γ

theorem sample_coordinate (i : ℕ) : MeasurePreserving (fun w : ℕ → ℝ => w i) sampleLaw γ := by
  refine ⟨measurable_pi_apply i,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have E : (fun w : ℕ → ℝ => w i) ⁻¹' s = Set.pi (↑({i} : Finset ℕ)) (fun _ => s) := by ext z; simp
  rw [E,sampleLaw,Measure.infinitePi_pi (fun _ : ℕ => γ) (fun _ _ => hs)]
  simp

theorem sample_indep : iIndepFun (fun i (w : ℕ → ℝ) => w i) sampleLaw := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  have E : (⋂ i ∈ S, (fun w : ℕ → ℝ => w i) ⁻¹' s i) = Set.pi (S : Set ℕ) s := by ext z; simp [Set.mem_pi]
  rw [E,sampleLaw,Measure.infinitePi_pi (fun _ : ℕ => γ) hs]
  exact Finset.prod_congr rfl fun i hi => ((sample_coordinate i).measure_preimage (hs i hi).nullMeasurableSet).symm

theorem sample_head (n : ℕ) : MeasurePreserving (fun w : ℕ → ℝ => fun i : Fin n => w i) sampleLaw (board (Fin n)) := by
  have ind := sample_indep.precomp (g := fun i : Fin n => i.val) Fin.val_injective
  have law := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (measurable_pi_apply (i.val:ℕ)).aemeasurable)).1 ind
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val),law.trans ?_⟩
  exact congrArg Measure.pi (funext fun i => (sample_coordinate i.val).map_eq)

def good (n : ℕ) (ε a t : ℝ) : Set (Fin (n+1) → ℝ) :=
  {h | ∀ x : Fin (n+1) → ℝ, (∀ j, 0≤x j) → energy x=1 → separated n ε x →
    (a-t)*sqrt (n+1:ℕ) ≤ dot h x}

theorem good_closed (n : ℕ) (ε a t : ℝ) : IsClosed (good n ε a t) := by
  have e : good n ε a t = ⋂ x : Fin (n+1) → ℝ, ⋂ (_ : ∀ j, 0≤x j), ⋂ (_ : energy x=1),
      ⋂ (_ : separated n ε x), {h | (a-t)*sqrt (n+1:ℕ) ≤ dot h x} := by ext h; simp [good]
  rw [e]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter
    fun _ => isClosed_le continuous_const (by unfold dot; fun_prop)

theorem constants {ε : ℝ} (he : 0<ε) (he' : ε≤2) :
    let k := sqrt (1/2); let t := k-k*ε^2/64; let a := k*ε^2/16
    0<t ∧ t<k ∧ 0<a ∧ a<t := by
  intro k t a
  have hk : 0<k := by dsimp [k]; positivity
  have ee : ε^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr he') (show 0≤2+ε by linarith)]
  have epos := mul_pos hk (sq_pos_of_pos he)
  dsimp only [t,a]
  refine ⟨?_,?_,?_,?_⟩ <;>
    nlinarith only [hk,epos,mul_le_mul_of_nonneg_left ee hk.le]

/-- Empty-mask column margin on the finite standard Gaussian law, uniform
in all directions of separated empirical shape. Arbitrary intersections of
closed halfspaces make the event measurable. -/
theorem column_prob {ε : ℝ} (he : 0<ε) (he' : ε≤2) :
    let k := sqrt (1/2); let t := k-k*ε^2/64; let a := k*ε^2/16
    Tendsto (fun n => (board (Fin (n+1))).real (good n ε a t)) atTop (𝓝 1) := by
  intro k t a
  have C := constants he he'
  change 0<t ∧ t<k ∧ 0<a ∧ a<t at C
  have sample := all_masks_margin sampleLaw (fun i (w : ℕ → ℝ) => w i) sample_coordinate
    (fun _ _ hij => sample_indep.indepFun hij) (fun _ => 0) (by simp)
    he he' (fun n => Fin (n+1))
  let head := fun n (w : ℕ → ℝ) (i : Fin (n+1)) => w i
  let F := fun n => (head n) ⁻¹' good n ε a t
  have ae : ∀ᵐ w ∂sampleLaw, ∀ᶠ n in atTop, w ∈ F n := by
    filter_upwards [sample] with w hw
    filter_upwards [hw] with n hn
    intro x hx hu bad
    let z := fun _ : Fin (n+1) => t
    have clipc : (fun i => Shape.clip t (z i)) = z := by funext i; simp [Shape.clip,z,C.1.le]
    have len : length₂ z = t*sqrt (n+1:ℕ) := by
      simp [length₂,energy,z,mul_comm]
      rw [sqrt_mul (by positivity),sqrt_sq C.1.le]
    have h := hn ∅ (Finset.empty_subset _) (by simp) x hx hu bad z t C.1.le (by rw [clipc,len])
    obtain ⟨y,unit,_,bound⟩ := h
    have yn : length₂ y=1 := by simp [length₂,unit]
    have dotb := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y z
    change dot y z ≤ length₂ y*length₂ z at dotb
    rw [yn,len,one_mul] at dotb
    simp only [masked,Finset.not_mem_empty,if_false,yn,one_mul] at bound
    change a*sqrt (n+1:ℕ) ≤ dot y z + dot (head n w) x at bound
    linarith
  have meas (n) : MeasurableSet (F n) := (good_closed n ε a t).measurableSet.preimage (sample_head (n+1)).measurable
  have lim := tendsto_integral_of_dominated_convergence (μ := sampleLaw)
    (F := fun n => (F n).indicator (fun _ => (1:ℝ))) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (fun n => (measurable_const.indicator (meas n)).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun w => by by_cases hw : w ∈ F n <;> simp [hw])
    (by filter_upwards [ae] with w hw; apply tendsto_const_nhds.congr'; filter_upwards [hw] with n hn; simp [hn])
  have E (n) : sampleLaw.real (F n)=(board (Fin (n+1))).real (good n ε a t) := by
    exact congrArg ENNReal.toReal ((sample_head (n+1)).measure_preimage (good_closed n ε a t).measurableSet.nullMeasurableSet)
  simpa only [integral_indicator_const _ (meas _),smul_eq_mul,mul_one,integral_const,measureReal_univ_eq_one,one_smul,E] using lim

end GameUniqueness.GaussianColumnEvent
