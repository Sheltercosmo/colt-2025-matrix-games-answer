import MatrixGames.MeasurableSaddleSelectors
import MatrixGames.AtomlessGeneralPosition
import MatrixGames.ConvexHullBandLaw
import MatrixGames.VertexCertificateProbability

/-! The two actual out-of-sample scores bracket one half. This turns the
two deletion estimates into concentration of the support fraction. -/
namespace GameUniqueness.MedianSupport
open Set MeasureTheory Filter
open scoped BigOperators

theorem symmetric_projection_median {J : Type*} [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (w : J → ℝ) (hw : IsStrategy w) :
    let ν := Measure.pi fun _ : J => μ
    ν.real {x | (∑ j, x j*w j) ≤ 0} = 1/2 ∧ ν.real {x | 0 ≤ ∑ j, x j*w j} = 1/2 := by
  classical
  let ν := Measure.pi fun _ : J => μ
  let f := fun x : J → ℝ => ∑ j, x j*w j
  have hf : Measurable f := by dsimp [f]; fun_prop
  let p : MvPolynomial J ℝ := ∑ j, MvPolynomial.X j * MvPolynomial.C (w j)
  have hv (x : J → ℝ) : MvPolynomial.eval x p = f x := by simp [p,f]
  have hp : p ≠ 0 := by
    intro h
    have H := hv (fun _ => 1)
    simp [h,f,hw.2] at H
  have hne : ∀ᵐ x ∂ν, f x ≠ 0 := by simpa only [← hv] using ae_eval_ne_zero μ p hp
  let L := {x | f x ≤ 0}
  let U := {x | 0 ≤ f x}
  have hL : MeasurableSet L := measurableSet_le hf measurable_const
  have hU : MeasurableSet U := measurableSet_le measurable_const hf
  have H := BandLaw.preserve_coordinates μ (fun (_ : J) x => -x) (fun _ => sym)
  have he : (fun (x : J → ℝ) j => -x j) ⁻¹' U = L := by
    ext x; simp [U,L,f,neg_mul,Finset.sum_neg_distrib]
  have eq₁ := congrArg ENNReal.toReal (H.measure_preimage hU.nullMeasurableSet)
  rw [he] at eq₁
  have eq₂ : Lᶜ =ᵐ[ν] U := by
    filter_upwards [hne] with x hx
    apply propext
    change (¬ f x ≤ 0) ↔ 0 ≤ f x
    exact ⟨fun h => (lt_of_not_ge h).le,fun h => not_le.mpr (lt_of_le_of_ne h hx.symm)⟩
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have c := measureReal_compl (μ := ν) hL
  rw [measureReal_univ_eq_one] at c
  have eq₃ : ν.real Lᶜ = ν.real U := congrArg ENNReal.toReal (measure_congr eq₂)
  change ν.real L = ν.real U at eq₁
  change ν.real L = 1/2 ∧ ν.real U = 1/2
  constructor <;> linarith

theorem scores_bracket {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (A : R → C → ℝ) :
    let F : ℝ := Selector.F (Measure.pi fun _ : C => μ) A
    let G : ℝ := Selector.G (Measure.pi fun _ : R => μ) A
    (F ≤ 1/2 ∧ 1/2 ≤ G) ∨ (G ≤ 1/2 ∧ 1/2 ≤ F) := by
  obtain ⟨hp,hq⟩ := Selector.optimal A
  let μr := Measure.pi fun _ : C => μ
  let μc := Measure.pi fun _ : R => μ
  haveI : IsProbabilityMeasure μr := by dsimp [μr]; infer_instance
  haveI : IsProbabilityMeasure μc := by dsimp [μc]; infer_instance
  have hF := (symmetric_projection_median μ sym (Selector.q A) hq.1).1
  have hG := (symmetric_projection_median μ sym (Selector.p A) hp.1).2
  have hG' : μc.real {x | 0 ≤ ∑ i, Selector.p A i*x i} = 1/2 := by simpa [mul_comm] using hG
  change (μr.real _ ≤ 1/2 ∧ 1/2 ≤ μc.real _) ∨ (μc.real _ ≤ 1/2 ∧ 1/2 ≤ μr.real _)
  by_cases h : Selector.v A ≤ 0
  · left
    exact ⟨(measureReal_mono (fun x hx => le_trans hx h) (measure_ne_top μr _)).trans hF.le,
      hG'.ge.trans (measureReal_mono (fun x hx => le_trans h hx) (measure_ne_top μc _))⟩
  · right
    have hv := (lt_of_not_ge h).le
    exact ⟨(measureReal_mono (fun x hx => le_trans hv hx) (measure_ne_top μc _)).trans hG'.le,
      hF.ge.trans (measureReal_mono (fun x hx => le_trans hx hv) (measure_ne_top μr _))⟩

theorem support_deviation_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q F G : Ω → ℝ) (h : ℝ)
    (bracket : ∀ x, (F x ≤ 1/2 ∧ 1/2 ≤ G x) ∨ (G x ≤ 1/2 ∧ 1/2 ≤ F x)) :
    μ.real {x | h ≤ |Q x-1/2|} ≤ μ.real {x | h ≤ |Q x-F x|} + μ.real {x | h ≤ |Q x-G x|} := by
  apply le_trans _ (measureReal_union_le _ _)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change (h ≤ |Q x-F x|) ∨ (h ≤ |Q x-G x|)
  by_contra H
  have h₁ := abs_lt.mp (show |Q x-F x| < h from lt_of_not_ge (fun e => H (Or.inl e)))
  have h₂ := abs_lt.mp (show |Q x-G x| < h from lt_of_not_ge (fun e => H (Or.inr e)))
  change h ≤ |Q x-1/2| at hx
  apply (not_lt_of_ge hx)
  rcases bracket x with a|a <;> apply abs_lt.mpr <;> constructor <;> linarith

/-- The negative transpose exchanges the two out-of-sample scores on the
actual unique equal-support game, including for selectors with arbitrary
finite enumeration conventions. -/
theorem reflected_scores {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (A : R → C → ℝ) (hu : UniqueEqualSupport A) :
    Selector.F (Measure.pi fun _ : R => μ) (dual A) = Selector.G (Measure.pi fun _ : R => μ) A ∧
    Selector.K (dual A) = Selector.K A := by
  obtain ⟨w,unique,x,y,hx,hy,size⟩ := hu
  obtain ⟨hv,hp,hq⟩ := Selector.eq_of_unique unique hx hy
  obtain ⟨hdp,hdq⟩ := Selector.optimal (dual A)
  have hrow : RowOptimalAt A (-Selector.v (dual A)) (Selector.q (dual A)) := by
    exact ⟨hdq.1,fun j => by
      have H := neg_le_neg (hdq.2 j)
      simpa [dual,rowPay,colPay,neg_mul,Finset.sum_neg_distrib,mul_comm] using H⟩
  have hcol : ColOptimalAt A (-Selector.v (dual A)) (Selector.p (dual A)) := by
    exact ⟨hdp.1,fun i => by
      have H := neg_le_neg (hdp.2 i)
      simpa [dual,rowPay,colPay,mul_neg,Finset.sum_neg_distrib,mul_comm] using H⟩
  have he := saddle_value_unique hrow hcol hx hy
  rw [he] at hrow hcol
  have ep := unique.1.unique hrow hx
  have eq := unique.2.unique hcol hy
  have hw : Selector.v (dual A) = -w := by linarith
  constructor
  · unfold Selector.F Selector.G
    rw [ep,hp,hv,hw]
    let E := {r : R → ℝ | ∑ i, r i*x i ≤ -w}
    have hm : MeasurableSet E := measurableSet_le
      (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _)) measurable_const
    have H := (BandLaw.preserve_coordinates μ (fun (_ : R) a => -a) (fun _ => sym)).measure_preimage
      hm.nullMeasurableSet
    have e : (fun (r : R → ℝ) i => -r i) ⁻¹' E = {r | w ≤ ∑ i, x i*r i} := by
      ext r; simp [E,neg_mul,Finset.sum_neg_distrib,mul_comm]
    rw [e] at H
    exact congrArg ENNReal.toNNReal H.symm
  · simp only [Selector.K,hp,eq]; exact size.symm

/-- Square flat iid arrays are invariant under negative transposition. -/
theorem flat_reflect (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) :
    MeasurePreserving (fun (z : Fin n × Fin n → ℝ) (u : Fin n × Fin n) => -z (u.2,u.1))
      (Measure.pi fun _ : Fin n × Fin n => μ) (Measure.pi fun _ : Fin n × Fin n => μ) := by
  let H := measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => μ) (Equiv.prodComm (Fin n) (Fin n))
  exact (BandLaw.preserve_coordinates μ (fun (_ : Fin n × Fin n) a => -a) (fun _ => sym)).comp H

end GameUniqueness.MedianSupport
