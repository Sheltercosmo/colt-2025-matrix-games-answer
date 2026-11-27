import MatrixGames.FiniteGameLaws
import MatrixGames.ValueMomentsFromTypicalTails
import MatrixGames.VertexCertificateProbability
import MatrixGames.SupportConcentration
import MatrixGames.AttainedSupportRange
import MatrixGames.PolynomialTieBounds
import MatrixGames.CentralProjectionDistribution
import MatrixGames.MixedLawExponentialUniqueness
import MatrixGames.WinningSupportLowerBound
import MatrixGames.MixedSingularityAndTieDecay
import MatrixGames.FixedBoardScoreCLT
import MatrixGames.AtomicSmallSupportWitness
import MatrixGames.MixedLawUniquenessAndScores
import MatrixGames.QuantitativeShape
import MatrixGames.FairSignSupportWindow

/-! A joint statement for the same iid law at every dimension. The finite
part is independent of all analytic inputs. The two asymptotic implications
are exposed separately, so each can be applied without assuming the other. -/
namespace GameUniqueness
open MeasureTheory Filter
open ActualDeletion ActualSupport Selector
open scoped Topology BigOperators

/-- Empirical shape of a sequence of deterministic test directions. The
coupling is with the positive part of a standard Gaussian, including its
atom at zero. Its first marginal samples each coefficient uniformly. -/
structure HalfNormalDirections where
  N : ℕ → ℕ
  grow : Tendsto N atTop atTop
  positive : ∀ n, 0 < N n
  v : (n : ℕ) → Fin (N n) → ℝ
  unit : ∀ n, ∑ j, (v n j)^2 = 1
  coupling : (n : ℕ) → Measure (Fin (N n) × ℝ)
  probability : ∀ n, IsProbabilityMeasure (coupling n)
  uniform_index : ∀ n j, ((coupling n).map Prod.fst).real {j} = (N n : ℝ)⁻¹
  normal : ∀ n, (coupling n).map Prod.snd = ProbabilityTheory.gaussianReal 0 1
  cost : Tendsto (fun n => ∫ w, |Real.sqrt (N n)*v n w.1-Real.sqrt 2*max w.2 0| ∂coupling n)
    atTop (𝓝 0)

noncomputable def HalfNormalDirections.rowLaw (D : HalfNormalDirections) (μ : Measure ℝ) (n : ℕ) :=
  WeightedChar.projectionLaw μ (fun j => Real.sqrt (D.N n)*D.v n j)

structure GameTheory (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop where
  finite : ∀ n (hn : 2 ≤ n), FiniteGameTheory μ n hn
  tight_witness : MeasurePreserving (fun x : ℝ => -x) μ μ →
    ∀ n : ℕ, 0 < n → ∀ a : ℝ, 0 < a → a < 1/2 →
    (law μ n n).real (TightFace.witness n ⌈a*n⌉₊)ᶜ ≤
      4*Real.exp (1/4-(n:ℝ)*(1/2-a)^2/16)
  mixed_exact_support : MeasurePreserving (fun x : ℝ => -x) μ μ →
    (AtomicBridge.atomMass μ).toReal < 1 →
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      (law μ n n).real (badSupportBoards n) ≤ C*Real.exp (-c*n)
  mixed_center_tie : MeasurePreserving (fun x : ℝ => -x) μ μ →
    (AtomicBridge.atomMass μ).toReal < 1 →
    ∃ c > 0, ∃ C > 0, ∀ (n : ℕ) (hn : 0 < n),
      (iidColumns μ n).real {A | boardValue hn A = 0} ≤ C*Real.exp (-c*n)
  fixed_scores : ∀ [NoAtoms μ], MeasurePreserving (fun x : ℝ => -x) μ μ →
    Tendsto (fun n : ℕ => PoissonBridge.boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨PoissonBridge.gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ)))
  mixed_scores : MeasurePreserving (fun x : ℝ => -x) μ μ → (AtomicBridge.atomMass μ).toReal < 1 →
    Tendsto (fun n : ℕ => PoissonBridge.boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨PoissonBridge.gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ)))
  endpoint_support_window : MeasurePreserving (fun x : ℝ => -x) μ μ → μ {0}=0 →
    ∀ b : ℝ, (∀ᵐ x ∂μ, x≤b) → 0<μ.real {b} → μ.real {b}<1 → ∀ ε>0,
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, let N := n+1
      (law μ N N).real {z | SupportRange.smallest z + 2*AtomicBridge.discreteGapBound N < SupportRange.largest z ∨
        (SupportRange.smallest z:ℝ) < (1/2-ε)*N ∨ (1/2+ε)*N < (SupportRange.largest z:ℝ)}
        ≤ C*Real.exp (-c*N)
  value_of_shape : MeasurePreserving (fun x : ℝ => -x) μ μ →
    Integrable (fun x : ℝ => x^2) μ → (∫ x : ℝ, x^2 ∂μ)=1 →
    (AtomicBridge.atomMass μ).toReal < 1 → ValueFromShape.ShapeInProbability μ →
    Tendsto (valueLaw μ 0 1) atTop (𝓝 targetValueLaw)
  moments_of_shape : MeasurePreserving (fun x : ℝ => -x) μ μ →
    Integrable (fun x : ℝ => x^2) μ → (∫ x : ℝ, x^2 ∂μ)=1 →
    (AtomicBridge.atomMass μ).toReal < 1 → QuantitativeShape.exponentialShape μ →
    ∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
      ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b|^s ∂(iidColumns μ (n+1)))
      atTop (𝓝 ((Real.pi/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)))
  sparse_saddle : MeasurePreserving (fun x : ℝ => -x) μ μ →
    ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → h ≤ 1 →
    (law μ n n).real (PoissonBridge.smallPair n ⌊(1/2+h)*n⌋₊)ᶜ ≤
      4*Real.exp (1/4-(n:ℝ)*h^2/16)
  winning_vertex : MeasurePreserving (fun x : ℝ => -x) μ μ → (∀ x : ℝ, μ {x} < 1) →
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ n d : ℕ, (d:ℝ) ≤ δ*(n+1) →
      (iidColumns μ (n+1)).real (WinningSupport.sparseWinner (n+1) d) ≤ Real.exp (-c*(n+1))
  tie_bound : MeasurePreserving (fun x : ℝ => -x) μ μ → μ ≠ Measure.dirac 0 →
    ∀ n : ℕ, ∀ hn : 0 < n, let a : ℝ := max (μ.real {0}) (1/2)
    (iidColumns μ n).real {b | boardValue hn b = 0} ≤ 8*a/((1-a)^2*Real.sqrt ((n:ℝ)+1))
  ties_vanish : MeasurePreserving (fun x : ℝ => -x) μ μ → μ ≠ Measure.dirac 0 →
    Tendsto (fun n : ℕ => (iidColumns μ (n+1)).real {b | boardValue (Nat.succ_pos n) b = 0})
      atTop (𝓝 0)
  fresh_row : MeasurePreserving (fun x : ℝ => -x) μ μ →
    Integrable (fun x : ℝ => x^2) μ → ∀ hV : 0 < ∫ x : ℝ, x^2 ∂μ,
    ∀ D : HalfNormalDirections, ∀ L > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : ℝ,
    |Real.sqrt (D.N n)*(D.rowLaw μ n).real (Set.Icc z (z+L)) -
     L*ProbabilityTheory.gaussianPDFReal 0 ⟨_,hV.le⟩ (z/Real.sqrt (D.N n))| ≤ ε
  support_tail : ∀ [NoAtoms μ], MeasurePreserving (fun x : ℝ => -x) μ μ →
    ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → h ≤ 1 →
      (law μ n n).real {z : Flat n n | h ≤ |(K (readBoard z):ℝ)/n-1/2|} ≤
        4*Real.exp (1/4-(n:ℝ)*h^2/16)
  support_variance : ∀ [NoAtoms μ], MeasurePreserving (fun x : ℝ => -x) μ μ →
    ∀ n : ℕ, 0 < n →
      (∫ z : Flat n n, ((K (readBoard z):ℝ)-(n:ℝ)/2)^2 ∂law μ n n) ≤
        64*Real.exp (1/4)*n ∧
      ProbabilityTheory.variance (fun z : Flat n n => (K (readBoard z):ℝ)) (law μ n n)
        ≤ 64*Real.exp (1/4)*n
  fixed_moments : Integrable (fun x : ℝ => x^2) μ → (∫ x, x^2 ∂μ) ≤ 1 →
    Tendsto (valueLaw μ 0 1) atTop (𝓝 targetValueLaw) → TypicalValueBounds μ →
    ∀ s : ℝ, 0 < s → Tendsto (fun k : ℕ =>
      ∫ b, |((k+1:ℕ):ℝ)*boardValue (Nat.succ_pos k) b|^s ∂(iidColumns μ (k+1))) atTop
      (𝓝 ((Real.pi/2)^s * ∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)))
  exact_support : MeasurePreserving (fun x : ℝ => -x) μ μ →
    ∀ rate : ℝ, 0 < rate →
    (∀ δ > 0, ∃ C₀ > 0, ∃ c₀ > 0, ∃ C₁ > 0,
      ∀ n, Nonempty (AtomicInputs μ n δ C₀ c₀ C₁ rate)) →
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      ((Measure.pi fun _ : Fin n × Fin n => μ) (badSupportBoards n)).toReal ≤ C * Real.exp (-c*n)

/-- Finite theory, fixed-order moment passage, and exponential optimal-face
uniqueness under their respective displayed inputs. -/
theorem iid_game_theory (μ : Measure ℝ) [IsProbabilityMeasure μ] : GameTheory μ where
  finite _ hn := iid_finite_game_theory μ hn
  tight_witness := SmoothedTightWitness.iid_tight_witness μ
  mixed_exact_support := MixedGeneral.exponential_unique_equal_support μ
  mixed_center_tie := AtomicBridge.mixed_tie_exponential μ
  fixed_scores := fun [_] => PoissonBridge.iid_fixed_score_clt μ
  mixed_scores := MixedGeneral.fixed_scores μ
  endpoint_support_window := AtomicBridge.endpoint_support_window μ
  value_of_shape := ValueFromShape.weak_value_of_shape μ
  moments_of_shape sym h₂ unit hd shape := (QuantitativeShape.value_and_moments μ sym h₂ unit hd shape).2
  sparse_saddle := PoissonBridge.iid_smallPair μ
  winning_vertex := WinningSupport.sparse_exponential μ
  tie_bound sym nonzero _ hn := TiePolynomial.iid_tie_bound μ sym nonzero hn
  ties_vanish := TieDecay.iid_tie_tendsto_zero μ
  fresh_row sym h₂ hV D _ hL := by
    letI (n : ℕ) : IsProbabilityMeasure (D.coupling n) := D.probability n
    exact Projection.halfNormal_projection_interval_density μ sym h₂ hV D.N D.grow D.positive
      D.v D.unit D.coupling D.uniform_index D.normal D.cost hL
  support_tail := fun [_] => SupportConcentration.iid_support_concentration μ
  support_variance := fun [_] => SupportConcentration.iid_support_variance μ
  fixed_moments h₂ unit weak H := iid_fixed_moments_of_weak_and_good_tails μ h₂ unit weak
    H.exceptional H.measurable H.C H.c H.K H.a H.c_pos H.K_nonneg H.a_pos H.rare H.tail
  exact_support := iid_atomic_equal_support_exponential_of_inputs μ

/-- The length-zero interval uses the Borel endpoints of the entire optimal
faces, including on exceptional boards. -/
theorem iid_zero_width_of_inputs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (rate : ℝ) (hr : 0 < rate)
    (inputs : ∀ δ > 0, ∃ C₀ > 0, ∃ c₀ > 0, ∃ C₁ > 0,
      ∀ n, Nonempty (AtomicInputs μ n δ C₀ c₀ C₁ rate)) :
    ∃ c > 0, ∃ C > 0, ∀ k : ℕ, (law μ (k+1) (k+1)).real
      {b | SupportRange.smallest b < SupportRange.largest b} ≤ C*Real.exp (-c*(k+1)) := by
  obtain ⟨c,hc,C,hC,H⟩ := (iid_game_theory μ).exact_support sym rate hr inputs
  refine ⟨c,hc,C,hC,fun k => ?_⟩
  have h := (SupportRange.width_failure_le (n := k+1) μ 0).trans (H (k+1) (Nat.succ_pos _))
  simpa using h

/-- For the same genuinely mixed laws the entire support-size range
collapses to one integer except with exponentially small probability. -/
theorem iid_mixed_zero_width (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (AtomicBridge.atomMass μ).toReal < 1) :
    ∃ c > 0, ∃ C > 0, ∀ k : ℕ, (law μ (k+1) (k+1)).real
      {b | SupportRange.smallest b < SupportRange.largest b} ≤ C*Real.exp (-c*(k+1)) := by
  obtain ⟨c,hc,C,hC,H⟩ := (iid_game_theory μ).mixed_exact_support sym hd
  refine ⟨c,hc,C,hC,fun k => ?_⟩
  simpa using (SupportRange.width_failure_le (n := k+1) μ 0).trans (H (k+1) (Nat.succ_pos _))

end GameUniqueness
