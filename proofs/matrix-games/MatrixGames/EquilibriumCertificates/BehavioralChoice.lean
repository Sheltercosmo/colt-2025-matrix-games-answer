import MatrixGames.EquilibriumCertificates.ComputableLotterySize
import MatrixGames.EquilibriumCertificates.FiniteExperimentBellman
import Mathlib.Probability.ConditionalProbability

/-! Conditional hidden seed laws at a public decision, including unreachable histories. -/
namespace GameUniqueness.EquilibriumCertificates.Behavioral
open MeasureTheory ProbabilityTheory Set Finset ReportLottery FiniteExperiment
open scoped BigOperators ENNReal
noncomputable section
variable {Ω Q : Type*} [MeasurableSpace Ω] [Fintype Q] {n m N : ℕ}

abbrev Kind (Q : Type*) := Bool ⊕ Q

/-- A true flag on the left reports, a false flag defers, and a right tag queries. -/
structure PrivateNode (Ω Q : Type*) [MeasurableSpace Ω] (n m : ℕ) where
  kind : Ω → Kind Q
  measurable_fiber : ∀ k, MeasurableSet (kind ⁻¹' {k})
  offer : Ω → Report n m
  offer_m : Measurable offer

structure PublicNode (Q : Type*) [Fintype Q] (n m N : ℕ) where
  lottery : Lottery (Kind Q)
  report : Fin N → Report n m

def fiber (c : PrivateNode Ω Q n m) (k : Kind Q) := c.kind ⁻¹' {k}

def conditional (μ : ProbabilityMeasure Ω) (S : Set Ω) : ProbabilityMeasure Ω := by
  classical
  by_cases hz : (μ:Measure Ω) S=0
  · exact μ
  · exact ⟨cond (μ:Measure Ω) S,cond_isProbabilityMeasure_of_finite hz (measure_ne_top _ _)⟩

theorem weighted_conditional (μ : ProbabilityMeasure Ω) (S U : Set Ω) (hs : MeasurableSet S) :
    (μ:Measure Ω).real S * (conditional μ S:Measure Ω).real U = (μ:Measure Ω).real (S∩U) := by
  classical
  by_cases hz : (μ:Measure Ω) S=0
  · simp [measureReal_def,hz,measure_mono_null inter_subset_left hz]
  · have e := congrArg ENNReal.toReal (cond_mul_eq_inter hs U (μ:Measure Ω))
    simpa only [conditional,dif_neg hz,measureReal_def,ProbabilityMeasure.coe_mk,ENNReal.toReal_mul,mul_comm] using e

def choiceLottery (c : PrivateNode Ω Q n m) (μ : ProbabilityMeasure Ω) : Lottery (Kind Q) where
  mass k := (μ:Measure Ω).real (fiber c k)
  nonneg _ := measureReal_nonneg
  total := by
    simpa only [fiber,Finset.coe_univ,preimage_univ,measureReal_univ_eq_one] using
      sum_measureReal_preimage_singleton (μ:=(μ:Measure Ω)) univ (fun k _ => c.measurable_fiber k)

def nextSeed (c : PrivateNode Ω Q n m) (μ : ProbabilityMeasure Ω) (k : Kind Q) :=
  conditional μ (fiber c k)

def reportLaw (c : PrivateNode Ω Q n m) (μ : ProbabilityMeasure Ω) :=
  ProbabilityMeasure.map (nextSeed c μ (.inl true)) c.offer_m.aemeasurable

def publicChoice (c : PrivateNode Ω Q n m) (μ : ProbabilityMeasure Ω) {ε γ : ℝ}
    (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) : PublicNode Q n m N :=
  ⟨choiceLottery c μ,(uniform_outputs_of_enough he hg hN (reportLaw c μ : Measure _)).choose⟩

theorem report_error (c : PrivateNode Ω Q n m) (μ : ProbabilityMeasure Ω) {ε γ : ℝ}
    (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) (A : Fin n → Fin m → ℝ) :
    |empirical A ε (publicChoice c μ he hg hN).report -
      (nextSeed c μ (.inl true):Measure Ω).real (c.offer ⁻¹' errors A ε)| ≤ γ := by
  have h := (uniform_outputs_of_enough he hg hN (reportLaw c μ : Measure _)).choose_spec A
  change |_ - ((nextSeed c μ (.inl true):Measure Ω).map c.offer).real (errors A ε)| ≤ γ at h
  simpa only [publicChoice,measureReal_def,Measure.map_apply c.offer_m (measurable_errors A ε)] using h

/-- Law of total probability over the public tags. The private continuation can
depend on the seed in any measurable way on each fiber. -/
theorem disintegrate (c : PrivateNode Ω Q n m) (μ : ProbabilityMeasure Ω)
    (U : Kind Q → Set Ω) (hm : ∀ k, MeasurableSet (U k)) :
    (μ:Measure Ω).real {z | z∈U (c.kind z)} =
      ∑ k, (choiceLottery c μ).mass k*(nextSeed c μ k:Measure Ω).real (U k) := by
  classical
  have eq : {z | z∈U (c.kind z)} = ⋃ k, fiber c k∩U k := by
    ext z
    constructor
    · intro h; exact mem_iUnion.mpr ⟨_,rfl,h⟩
    · intro h
      obtain ⟨k,hk,hz⟩ := mem_iUnion.mp h
      change z∈U (c.kind z)
      rw [show c.kind z=k from hk]
      exact hz
  have dj : Pairwise (Function.onFun Disjoint (fun k => fiber c k∩U k)) := by
    intro a b ne
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    exact ne ((show c.kind z=a from h₁.1).symm.trans h₂.1)
  rw [eq,measureReal_iUnion_fintype dj (fun k => (c.measurable_fiber k).inter (hm k))]
  exact sum_congr rfl fun k _ => (weighted_conditional μ _ _ (c.measurable_fiber k)).symm

end
end GameUniqueness.EquilibriumCertificates.Behavioral
