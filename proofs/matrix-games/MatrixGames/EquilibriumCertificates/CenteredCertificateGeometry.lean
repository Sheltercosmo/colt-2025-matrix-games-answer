import MatrixGames.EquilibriumCertificates.RandomBoardCertificates
import MatrixGames.CenteredMatrixGames

/-! # Certificates for boards symmetric about an arbitrary center -/
namespace GameUniqueness.EquilibriumCertificates
open MeasureTheory Real Filter Residual ActualSupport ActualDeletion
open scoped Topology ENNReal BigOperators
noncomputable section
variable {R C : Type*} [Fintype R] [Fintype C]

def subtractBoard (A : R → C → ℝ) (b : ℝ) := fun i j => A i j-b

private theorem center_row (A : R → C → ℝ) (b : ℝ) {q : C → ℝ} (hq : IsStrategy q) (i : R) :
    rowPay (subtractBoard A b) q i = rowPay A q i - b := by
  simp [subtractBoard,rowPay,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hq.2]
private theorem center_col (A : R → C → ℝ) (b : ℝ) {p : R → ℝ} (hp : IsStrategy p) (j : C) :
    colPay (subtractBoard A b) p j = colPay A p j - b := by
  simp [subtractBoard,colPay,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2]
private theorem center_base (A : R → C → ℝ) (b : ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) :
    baseline (subtractBoard A b) p q = baseline A p q - b := by
  simp [baseline,center_row A b hq,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2]
private theorem center_rowSlack (A : R → C → ℝ) (b ε : ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (i : R) :
    rowSlack (subtractBoard A b) ε p q i = rowSlack A ε p q i := by
  rw [rowSlack,center_row A b hq,center_base A b hp hq,rowSlack]; ring
private theorem center_colSlack (A : R → C → ℝ) (b ε : ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (j : C) :
    colSlack (subtractBoard A b) ε p q j = colSlack A ε p q j := by
  rw [colSlack,center_col A b hp,center_base A b hp hq,colSlack]; ring

def subtractAnswer {A : R → C → ℝ} {ε : ℝ} (b : ℝ) (x : StrictAnswer A ε) :
    StrictAnswer (subtractBoard A b) ε :=
  ⟨x.p,x.q,x.rowStrategy,x.colStrategy,fun i hi => (center_rowSlack _ _ _ x.rowStrategy x.colStrategy i).symm ▸ x.rowStrict i hi,
    fun j hj => (center_colSlack _ _ _ x.rowStrategy x.colStrategy j).symm ▸ x.colStrict j hj⟩

theorem subtractAnswer_cost {A : R → C → ℝ} {ε : ℝ} (b η : ℝ) (x : StrictAnswer A ε) :
    footprint (subtractAnswer b x) = footprint x ∧ precision η (subtractAnswer b x) = precision η x := by
  refine ⟨rfl,?_⟩
  simp only [precision,subtractAnswer,center_rowSlack _ _ _ x.rowStrategy x.colStrategy,
    center_colSlack _ _ _ x.rowStrategy x.colStrategy]

/-- Simultaneous finite-variance certificate lower bounds for the original,
uncentered iid board, including distributions with atoms at the center. -/
theorem shifted_random_board_certificate (μ : Measure ℝ) [IsProbabilityMeasure μ] (b σ : ℝ)
    (sym : MeasurePreserving (fun x : ℝ => 2*b-x) μ μ)
    (second : Integrable (fun x : ℝ => (x-b)^2) μ) (hs : 0<σ)
    (var : (∫ x : ℝ, (x-b)^2 ∂μ) = σ^2) (ε : ℕ → ℝ) (η : ℝ)
    (he : ∀ n, 0<ε n) (rate : Tendsto (fun N : ℕ => ε N*sqrt N) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z |
      ∃ x : StrictAnswer (readBoard z) (ε (n+1)),
        ¬ ((((n+1:ℕ):ℝ)^2/8 ≤ (footprint x : ℝ)) ∧
          η^2*(n+1:ℕ)/(32*(ε (n+1))^2) ≤ (precision η x).toReal)}) atTop (𝓝 0) := by
  let ν := CenteredGame.center μ b
  have p : MeasurePreserving (fun x : ℝ => x-b) μ ν := ⟨measurable_id.sub_const b,rfl⟩
  have refl : MeasurePreserving (fun x : ℝ => -x) ν ν := by
    refine ⟨measurable_neg,?_⟩
    rw [←p.map_eq,Measure.map_map measurable_neg p.measurable]
    calc
      _ = μ.map ((fun x : ℝ => x-b) ∘ (fun x : ℝ => 2*b-x)) := by congr 1; funext x; dsimp; ring
      _ = _ := by rw [←Measure.map_map p.measurable sym.measurable,sym.map_eq]
  have meas : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have vr : (∫ x : ℝ,x^2 ∂ν) = σ^2 := by
    rw [←p.map_eq,integral_map p.measurable.aemeasurable meas.aestronglyMeasurable]
    exact var
  have H := random_board_certificate_lower ν refl ((p.integrable_comp meas.aestronglyMeasurable).mp second)
    σ hs vr ε η he rate
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ H
  apply Eventually.of_forall
  intro n
  let N := n+1
  let shift (z : Flat N N) := fun a => z a-b
  have lawmap : MeasurePreserving shift (law μ N N) (law ν N N) := measurePreserving_pi _ _ fun _ => p
  let bad := {z : Flat N N | ∃ x : StrictAnswer (readBoard z) (ε N),
      ¬ ((N:ℝ)^2/8 ≤ (footprint x:ℝ) ∧ η^2*N/(32*(ε N)^2) ≤ (precision η x).toReal)}
  change (law μ N N).real bad ≤ (law ν N N).real bad
  have sub : bad ⊆ shift ⁻¹' bad := by
    rintro z ⟨x,hx⟩
    refine ⟨subtractAnswer b x,?_⟩
    have eq := subtractAnswer_cost b η x
    simpa only [eq.1,eq.2] using hx
  haveI : IsProbabilityMeasure (law ν N N) := by unfold law; infer_instance
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine (measure_mono sub).trans ?_
  rw [←lawmap.map_eq]
  exact Measure.le_map_apply lawmap.measurable.aemeasurable _

end
end GameUniqueness.EquilibriumCertificates
