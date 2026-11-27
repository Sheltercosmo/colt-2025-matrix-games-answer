import MatrixGames.ModerateThresholdSlopes
import MatrixGames.TypicalValueTailsFromScores
import MatrixGames.ValueWeakConvergenceFromShape

/-! Quantitative coordinate shape alone implies both the weak value limit
and every fixed value moment. No assumption on game values or their tails
appears in the geometric input. -/
namespace GameUniqueness.QuantitativeShape
open Set MeasureTheory Filter ValueFromShape ActualSupport ActualDeletion
open scoped Topology

def shapeFailure (η : ℝ) (n : ℕ) : Set (Flat (n+1) (n+1)) :=
  {z | ¬ (Close (Selector.q (readBoard z)) η ∧ Close (Selector.p (readBoard z)) η)}

def rareAt (μ : Measure ℝ) (η : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    (law μ (n+1) (n+1)).real (shapeFailure η n) ≤ C*Real.exp (-c*(n+1))

def exponentialShape (μ : Measure ℝ) : Prop := ∀ η>0, rareAt μ η

theorem in_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : exponentialShape μ) :
    ShapeInProbability μ := by
  intro η hη
  obtain ⟨C,_,c,hc,H⟩ := h η hη
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) H
  simpa only [Function.comp_def,Nat.cast_succ,neg_mul,mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hc)).const_mul C

/-- One fixed tolerance, determined by the entry law, suffices for the
entire typical-board tail estimate. -/
theorem typical_at_one_tolerance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) :
    ∃ η>0, rareAt μ η → Nonempty (TypicalValueBounds μ) := by
  obtain ⟨a,ha,η,hη,M,H⟩ := ModerateShape.board_slopes μ sym h₂ hV
  refine ⟨η,hη,?_⟩
  rintro ⟨C,hC,c,hc,rare⟩
  apply TypicalFromScores.of_slope μ sym hd a ha (shapeFailure η) C c hC.le hc rare
  filter_upwards [eventually_ge_atTop M] with n hn
  intro z hz
  have h := Classical.not_not.mp hz
  exact H (n+1) (by omega) (Nat.succ_pos n) z h.1 h.2

/-- For variance-one entries a single quantitative shape hypothesis implies
the actual Gaussian value law and all fixed absolute moments. -/
theorem value_and_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x : ℝ, x^2 ∂μ)=1)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : exponentialShape μ) :
    Tendsto (valueLaw μ 0 1) atTop (𝓝 targetValueLaw) ∧ ∀ s : ℝ, 0<s →
    Tendsto (fun n : ℕ => ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b|^s ∂(iidColumns μ (n+1)))
      atTop (𝓝 ((Real.pi/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ))) := by
  have hV : 0 < ∫ x : ℝ, x^2 ∂μ := by rw [unit]; exact zero_lt_one
  have weak := weak_value_of_shape μ sym h₂ unit hd (in_probability μ shape)
  obtain ⟨η,hη,H⟩ := typical_at_one_tolerance μ sym h₂ hV hd
  obtain ⟨bounds⟩ := H (shape η hη)
  exact ⟨weak,iid_fixed_moments_of_weak_and_good_tails μ h₂ unit.le weak bounds.exceptional
    bounds.measurable bounds.C bounds.c bounds.K bounds.a bounds.c_pos bounds.K_nonneg
    bounds.a_pos bounds.rare bounds.tail⟩

end GameUniqueness.QuantitativeShape
