import MatrixGames.AtomicRectangleDegrees
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

noncomputable def degree (μ : Measure ℝ) {N : ℕ} (x : Fin N → ℝ) : ℕ :=
  (univ.filter (fun j => x j ∈ atomSet μ)).card

theorem measurable_degree (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    Measurable (degree μ : (Fin N → ℝ) → ℕ) := by
  change Measurable (fun x : Fin N → ℝ => (univ.filter (fun j => x j ∈ atomSet μ)).card)
  simp_rw [Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite ((atomSet_countable μ).measurableSet.preimage (measurable_pi_apply i))
    measurable_const measurable_const

/-- A uniform Bernoulli bound. Its rate depends only on the upper bound d on
the one-coordinate success probability and on the larger target fraction b. -/
theorem marked_chernoff (d b : ℝ) (hd : 0 ≤ d) (hhdb : d < b) :
    ∃ c > 0, ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (S : Set α), MeasurableSet S → μ.real S ≤ d → ∀ (I : Type) [Fintype I],
      (Measure.pi fun _ : I => μ).real
        {x | b*(Fintype.card I) ≤ ((univ.filter (fun i => x i ∈ S)).card : ℝ)} ≤
        Real.exp (-c*(Fintype.card I)) := by
  have hb₀ : 0 < b := hd.trans_lt hhdb
  let h := (b-d)/(2*b)
  have hh : 0 < h := div_pos (sub_pos.mpr hhdb) (by positivity)
  have hh' : h < 1 := (div_lt_one (by positivity : 0 < 2*b)).mpr (by linarith)
  have he : d/(1-h) < b := by
    rw [div_lt_iff₀ (by linarith)]
    have e : b*(1-h) = (b+d)/2 := by
      dsimp [h]
      field_simp [ne_of_gt hb₀]
      ring
    linarith
  let c := h*(b-d/(1-h))
  refine ⟨c,mul_pos hh (sub_pos.mpr he),?_⟩
  intro α _ μ _ S hset hmass I _
  let N := Fintype.card I
  let g := fun x : α => 1+S.indicator (fun _ => Real.exp h-1) x
  have hg : Integrable g μ := (integrable_const 1).add ((integrable_const _).indicator hset)
  have hgval (x : α) : g x = if x ∈ S then Real.exp h else 1 := by
    by_cases hx : x ∈ S <;> simp [g,hx]
  have mean : (∫ x, g x ∂μ) = 1+μ.real S*(Real.exp h-1) := by
    rw [show (∫ x, g x ∂μ) = _ from integral_add (integrable_const 1) ((integrable_const _).indicator hset),
      integral_const,integral_indicator hset,integral_const]
    simp [smul_eq_mul,measureReal_def]
  have hmean : (∫ x, g x ∂μ) ≤ Real.exp (h*d/(1-h)) := by
    rw [mean]
    have H := Real.exp_bound_div_one_sub_of_interval hh.le hh'
    have hx : Real.exp h-1 ≤ h/(1-h) := by
      apply le_trans (sub_le_sub_right H 1)
      exact Eq.le (by field_simp [ne_of_gt (show 0 < 1-h by linarith)])
    have hhx := mul_le_mul_of_nonneg_left hx hd
    have hex := Real.add_one_le_exp (h*d/(1-h))
    have hdmg := mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hh.le))
    linarith [show d*(h/(1-h)) = h*d/(1-h) by ring]
  let P := Measure.pi fun _ : I => μ
  let F := fun x : I → α => ∏ i, g (x i)
  have hf (x : I → α) : F x = Real.exp (h*((univ.filter (fun i => x i ∈ S)).card : ℝ)) := by
    dsimp [F]
    simp only [hgval,← Finset.prod_filter,Finset.prod_const]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  letI : MeasureSpace α := ⟨μ⟩
  letI : SigmaFinite (volume : Measure α) := inferInstanceAs (SigmaFinite μ)
  have hfI : Integrable F P := Integrable.fintype_prod (f := fun _ : I => g) (fun _ => hg)
  have eqI : (∫ x, F x ∂P) = (∫ x, g x ∂μ)^N := by
    exact integral_fintype_prod_eq_pow I g
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := F)
    (ae_of_all _ fun x => (hf x).symm ▸ (Real.exp_pos _).le) hfI (Real.exp (h*(b*N)))
  have hE : {x : I → α | Real.exp (h*(b*N)) ≤ F x} = {x | b*N ≤ ((univ.filter (fun i => x i ∈ S)).card : ℝ)} := by
    ext x
    simp [hf,hh]
  rw [hE,eqI] at mk
  have hp := pow_le_pow_left₀ (integral_nonneg fun x => by rw [hgval]; split_ifs <;> positivity) hmean N
  rw [← Real.exp_nat_mul] at hp
  have H := (le_div_iff₀ (Real.exp_pos (h*(b*N)))).mpr ((mul_comm _ _).trans_le (mk.trans hp))
  apply H.trans_eq
  rw [← Real.exp_sub]
  congr 1
  dsimp [c]
  ring

/-- Exponential upper tail for the actual total-atom count in one iid row. -/
theorem degree_chernoff (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ)
    (hb : (atomMass μ).toReal < b) : ∃ c > 0, ∀ N : ℕ,
      (Measure.pi fun _ : Fin N => μ).real {x | b*N ≤ (degree μ x : ℝ)} ≤ Real.exp (-c*N) := by
  obtain ⟨c,hc,H⟩ := marked_chernoff _ b ENNReal.toReal_nonneg hb
  refine ⟨c,hc,fun N => ?_⟩
  simpa only [degree,Fintype.card_fin] using
    H ℝ μ (atomSet μ) (atomSet_countable μ).measurableSet le_rfl (Fin N)

def highDegrees (μ : Measure ℝ) (N : ℕ) (b : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | (∃ i, b*N ≤ (degree μ (A i) : ℝ)) ∨
    ∃ j, b*N ≤ (degree μ (fun i => A i j) : ℝ)}

theorem highDegrees_chernoff (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ)
    (hb : (atomMass μ).toReal < b) : ∃ c > 0, ∀ n : ℕ,
      (iidColumns μ (n+1)).real (highDegrees μ (n+1) b) ≤
        2*(n+1)*Real.exp (-c*(n+1)) := by
  obtain ⟨c,hc,h⟩ := degree_chernoff μ b hb
  refine ⟨c,hc,?_⟩
  intro n
  let U := Fin (n+1)
  let ν := Measure.pi fun _ : U => μ
  let P := iidColumns μ (n+1)
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  let D : Set (U → ℝ) := {x | b*((n+1:ℕ):ℝ) ≤ (degree μ x : ℝ)}
  have hm : MeasurableSet D := measurableSet_le measurable_const
    ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_degree μ (n+1)))
  have row (i : U) : MeasurePreserving (fun A : U → U → ℝ => A i) P ν := by
    have sndMP : MeasurePreserving Prod.snd ((Measure.pi fun _ : Fin n => ν).prod ν) ν :=
      ⟨measurable_snd,by simp⟩
    exact sndMP.comp (iid_delete_chart ν i)
  have union_bound (G : U → (U → U → ℝ) → U → ℝ) (hG : ∀ i, MeasurePreserving (G i) P ν) :
      P.real (⋃ i, G i ⁻¹' D) ≤ (n+1)*Real.exp (-c*(n+1)) := by
    apply (measureReal_iUnion_fintype_le (μ := P) _).trans
    calc
      _ ≤ ∑ _i : U, Real.exp (-c*(n+1)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Measure.real,(hG i).measure_preimage hm.nullMeasurableSet]
        simpa [ν,D,U] using h (n+1)
      _ = _ := by simp [U]
  have h₁ := union_bound (fun i A => A i) row
  have h₂ := union_bound (fun j A i => A i j) (fun j => (row j).comp (iidColumns_transpose μ (n+1)))
  have eqn : highDegrees μ (n+1) b = (⋃ i : U, (fun A : U → U → ℝ => A i) ⁻¹' D) ∪
      (⋃ j : U, (fun A : U → U → ℝ => fun i => A i j) ⁻¹' D) := by
    ext A
    simp only [highDegrees,D,mem_setOf_eq,mem_union,mem_iUnion,Set.mem_preimage]
    rfl
  rw [eqn]
  exact (measureReal_union_le (μ := P) _ _).trans (by linarith)

end GameUniqueness.AtomicBridge
