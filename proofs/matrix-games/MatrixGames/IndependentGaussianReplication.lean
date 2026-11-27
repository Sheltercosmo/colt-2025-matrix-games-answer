import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! Two independent copies of a finite standard Gaussian vector can be
combined coordinatewise. The formula includes vanishing coefficients. -/
namespace GameUniqueness.GaussianCopy
open ProbabilityTheory MeasureTheory Complex
noncomputable section
abbrev γ := gaussianReal 0 1
abbrev board (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => γ)

theorem combine_scalar (a b : ℝ) : MeasurePreserving (fun z : ℝ×ℝ => a*z.1+b*z.2)
    (γ.prod γ) (γ.map (fun x => Real.sqrt (a^2+b^2)*x)) := by
  refine ⟨by fun_prop,Measure.ext_of_charFun (funext fun t => ?_)⟩
  let s := Real.sqrt (a^2+b^2)
  let f := fun r x : ℝ => exp ((r:ℂ)*(x:ℂ)*I)
  have mf (r : ℝ) : Measurable (f r) := by dsimp [f]; fun_prop
  have cg (r : ℝ) : (∫ x, f r x ∂γ) = exp (-(r:ℂ)^2/2) := by
    rw [show (∫ x, f r x ∂γ) = charFun γ r from (charFun_apply_real r).symm]
    simp [γ,charFun_gaussianReal,neg_div]
  have hleft : charFun ((γ.prod γ).map (fun z : ℝ×ℝ => a*z.1+b*z.2)) t =
      (∫ x, f (t*a) x ∂γ)*(∫ x, f (t*b) x ∂γ) := by
    rw [charFun_apply_real,integral_map (by fun_prop) (mf t).aestronglyMeasurable]
    rw [←integral_prod_mul (f (t*a)) (f (t*b))]
    apply integral_congr_ae (.of_forall fun z => ?_)
    dsimp [f]; rw [← exp_add]
    congr 1; push_cast; ring
  have hright : charFun (γ.map (fun x => s*x)) t = ∫ x, f (t*s) x ∂γ := by
    rw [charFun_apply_real,integral_map (by fun_prop) (mf t).aestronglyMeasurable]
    apply integral_congr_ae (.of_forall fun x => ?_)
    dsimp [f]; congr 1; push_cast; ring
  rw [hleft,hright,cg,cg,cg,←exp_add]
  have hs : (s:ℂ)^2=(a:ℂ)^2+(b:ℂ)^2 := by exact_mod_cast (Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity))
  congr 1; push_cast; linear_combination (t:ℂ)^2/2*hs

theorem combine (ι : Type*) [Fintype ι] (a b : ℝ) :
    MeasurePreserving (fun z : ι → ℝ×ℝ => fun i => a*(z i).1+b*(z i).2)
      (Measure.pi fun _ : ι => γ.prod γ)
      ((board ι).map (fun z i => Real.sqrt (a^2+b^2)*z i)) := by
  let s := Real.sqrt (a^2+b^2)
  have H : MeasurePreserving (fun z : ι → ℝ => fun i => s*z i) (board ι)
      (Measure.pi fun _ : ι => γ.map (fun x => s*x)) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop,rfl⟩
  rw [H.map_eq]
  exact measurePreserving_pi _ _ fun _ => combine_scalar a b

theorem combine_prod (ι : Type*) [Fintype ι] (a b : ℝ) :
    MeasurePreserving (fun z : (ι → ℝ)×(ι → ℝ) => fun i => a*z.1 i+b*z.2 i)
      ((board ι).prod (board ι)) ((board ι).map (fun z i => Real.sqrt (a^2+b^2)*z i)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have h : MeasurePreserving e (Measure.pi fun _ : ι => γ.prod γ) ((board ι).prod (board ι)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι _ _
  exact (combine ι a b).comp h.symm

end
end GameUniqueness.GaussianCopy
