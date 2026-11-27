import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! Testing planar probability laws against continuous functions of their
two periodic coordinates, using the dense trigonometric polynomials. -/
namespace GameUniqueness.Curtiss
noncomputable section
open MeasureTheory Filter Complex UnitAddTorus Submodule Set
open scoped Topology Real
abbrev Plane := ℝ × ℝ
abbrev Torus := UnitAddTorus (Fin 2)

def wrap (R : ℝ) (z : Plane) : Torus := fun i => ((![z.1/(2*π*R),z.2/(2*π*R)] i : ℝ) : UnitAddCircle)

theorem continuous_wrap (R : ℝ) : Continuous (wrap R) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [wrap] <;> fun_prop

theorem fourier_wrap {R : ℝ} (hr : 0 < R) (n : Fin 2 → ℤ) (z : Plane) :
    mFourier n (wrap R z) = exp (I*((n 0:ℝ)/R*z.1+(n 1:ℝ)/R*z.2)) := by
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two]
  change fourier (n 0) ((z.1/(2*π*R):ℝ):UnitAddCircle) *
    fourier (n 1) ((z.2/(2*π*R):ℝ):UnitAddCircle) = _
  rw [fourier_coe_apply,fourier_coe_apply,← exp_add]
  congr 1
  push_cast
  have hR : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

private def avg (μ : Measure Plane) (R : ℝ) (f : C(Torus,ℂ)) := ∫ z, f (wrap R z) ∂μ
private theorem int_torus (μ : Measure Plane) [IsProbabilityMeasure μ] (R : ℝ) (f : C(Torus,ℂ)) :
    Integrable (fun z => f (wrap R z)) μ :=
  (integrable_const ‖f‖).mono' ((f.continuous.comp (continuous_wrap R)).measurable.aestronglyMeasurable)
    (.of_forall fun z => f.norm_coe_le_norm (wrap R z))

private theorem avg_dist (μ : Measure Plane) [IsProbabilityMeasure μ] (R : ℝ) (f g : C(Torus,ℂ)) :
    dist (avg μ R f) (avg μ R g) ≤ dist f g := by
  rw [dist_eq_norm,avg,avg,←integral_sub (int_torus μ R f) (int_torus μ R g),dist_eq_norm]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ _z : Plane, ‖f-g‖ ∂μ := integral_mono_of_nonneg
      (.of_forall fun _ => norm_nonneg _) (integrable_const _) (.of_forall fun z => (f-g).norm_coe_le_norm _)
    _ = _ := by simp

theorem periodic_tests (P : ℕ → Measure Plane) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Plane) [IsProbabilityMeasure Q] {R : ℝ} (hr : 0 < R)
    (H : ∀ t s : ℝ, Tendsto (fun n => ∫ z, exp (I*(t*z.1+s*z.2)) ∂P n) atTop
      (𝓝 (∫ z, exp (I*(t*z.1+s*z.2)) ∂Q))) (f : C(Torus,ℂ)) :
    Tendsto (fun n => ∫ z, f (wrap R z) ∂P n) atTop (𝓝 (∫ z, f (wrap R z) ∂Q)) := by
  let S := span ℂ (range (mFourier (d:=Fin 2)))
  have hc : f ∈ closure (S : Set C(Torus,ℂ)) := by
    change f ∈ S.topologicalClosure
    dsimp only [S]; rw [span_mFourier_closure_eq_top]; trivial
  have hs (g : C(Torus,ℂ)) (hg : g ∈ S) :
      Tendsto (fun n => avg (P n) R g) atTop (𝓝 (avg Q R g)) := by
    induction hg using span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      simpa only [avg,fourier_wrap hr,ofReal_div] using H ((n 0:ℝ)/R) ((n 1:ℝ)/R)
    | zero => simp [avg]
    | add x y _ _ hx hy =>
      simpa only [avg,ContinuousMap.add_apply,integral_add (int_torus _ _ _) (int_torus _ _ _)] using hx.add hy
    | smul a x _ hx =>
      simpa only [avg,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul] using hx.const_mul a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hc (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hs g hg) (ε/3) (by positivity)] with n hn
  change dist (avg (P n) R f) (avg Q R f) < ε
  have tr := dist_triangle4 (avg (P n) R f) (avg (P n) R g) (avg Q R g) (avg Q R f)
  have a := avg_dist (P n) R f g
  have b := avg_dist Q R g f
  rw [dist_comm g f] at b
  linarith

end
end GameUniqueness.Curtiss
