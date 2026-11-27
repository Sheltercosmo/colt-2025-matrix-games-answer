import MatrixGames.OptimalVertexLatticeBounds

/-! A leave-one-row-out finite certificate estimate for exact uniqueness.
The list can be random, depending on the other rows, and the exceptional
board events need not be measurable. -/
namespace GameUniqueness.ObservableTieBound
open MeasureTheory Set Filter Real ActualDeletion ActualSupport VertexLatticeBounds
open scoped BigOperators Topology ENNReal

theorem finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (n : ℕ) (e : ℝ) (he : 0<e) (W : Set (Flat (n+1) (n+1)))
    (dense : ∀ A∈W, ∀ v p q, RowOptimalAt (readBoard A) v p → IsVertex (ColOptimalAt (readBoard A) v) q →
      (1/4:ℝ)*(n+1:ℕ)≤((support q).card:ℝ))
    (pool : Fin (n+1) → (Fin n → Fin (n+1) → ℝ) → Finset (BasisMasks (Fin (n+1)) (Fin (n+1))))
    (meas : ∀ i k, MeasurableSet {d | k∈pool i d})
    (cap : ∀ i d, (pool i d).card≤⌊exp ((e/2)*(n+1:ℕ))⌋₊)
    (localize : ∀ (A : Fin (n+1) → Fin (n+1) → ℝ), (fun ij : Fin (n+1) × Fin (n+1) => A ij.1 ij.2)∈W →
      ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
        ∀ I⊆tightRows A v q, I.card=(support q).card → ∀ i, (I,support q)∈pool i (omitRow i A)) :
    let N := n+1
    (law μ N N).real (badSupportBoards N)≤2*((law μ N N).real Wᶜ+
      (iidColumns μ N).real (badVertices μ N (1/4) e)+(4/e)*exp (-(e/4)*N)) := by
  let N := n+1
  let ν := Measure.pi fun _ : Fin N => μ
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ))
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  let F := fun A : Fin N → Fin N → ℝ => fun ij : Fin N × Fin N => A ij.1 ij.2
  let V := badVertices μ N (1/4) e
  let exc := F ⁻¹' Wᶜ ∪ V
  let L := ⌊exp ((e/2)*N)⌋₊
  let p₀ := ENNReal.ofReal (exp (-e*N))
  have ready {A} (away : A∉exc) : F A∈W := Classical.byContradiction (fun h => away (Or.inl h))
  have one := iid_col_surplus_bound ν pool meas L cap p₀ exc
    (fun A away v p q hp hq I hi sz i _ _ => localize A (ready away) v p q hp hq I hi sz i) (by
      intro A away v p q hp hq
      have sm : ν.real {r | rowDot r q=v}≤exp (-e*N) := le_of_not_gt
        (fun h => away (Or.inr ⟨v,p,q,v,hp,hq,dense (F A) (ready away) v p q hp hq,h⟩))
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal sm))
  change P {A | ColSurplus A}≤P exc+(N:ℝ≥0∞)*(L*p₀) at one
  have fin : P exc+(N:ℝ≥0∞)*(L*p₀)≠⊤ := by dsimp [p₀]; finiteness
  have prob := ENNReal.toReal_mono fin one
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by dsimp [p₀]; finiteness)] at prob
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,p₀,ENNReal.toReal_ofReal (exp_pos _).le] at prob
  have zero : P.real (F ⁻¹' Wᶜ) = (law μ N N).real Wᶜ :=
    congrArg ENNReal.toReal ((iidColumns_flatten μ N).measure_preimage_equiv Wᶜ)
  have ex : P.real exc≤(law μ N N).real Wᶜ+P.real V :=
    (measureReal_union_le _ _).trans_eq (congrArg (fun z => z+P.real V) zero)
  have budget : (N:ℝ)*(L*exp (-e*N))≤(4/e)*exp (-(e/4)*N) := by
    have ne : (N:ℝ)≤(4/e)*exp ((e/4)*N) := by
      have h := add_one_le_exp ((e/4)*(N:ℝ))
      calc _ = (4/e)*((e/4)*(N:ℝ)) := by field_simp; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
    calc _ ≤ (N:ℝ)*(exp ((e/2)*N)*exp (-e*N)) := by gcongr; apply Nat.floor_le (exp_pos _).le
         _ ≤ ((4/e)*exp ((e/4)*N))*(exp ((e/2)*N)*exp (-e*N)) :=
           mul_le_mul_of_nonneg_right ne (by positivity)
         _ = _ := by rw [mul_assoc,←exp_add,←exp_add]; congr 2; ring
  have hcol : P.real {A | ColSurplus A}≤(law μ N N).real Wᶜ+P.real V+(4/e)*exp (-(e/4)*N) :=
    prob.trans (add_le_add ex budget)
  have both := ENNReal.toReal_mono (show 2 * P {A | ColSurplus A}≠⊤ by finiteness) (iid_bad_support_le_double_surplus μ sym n)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at both
  exact both.trans (mul_le_mul_of_nonneg_left hcol zero_le_two)

/-- A bound verified from sufficiently large dimensions gives the displayed
finite-dimensional probability bound after enlarging its prefactor. -/
theorem positive_sizes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {K c : ℝ} (hK : 0<K) (hc : 0<c)
    (tail : ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real (badSupportBoards (n+1))≤K*exp (-c*(n+1:ℕ))) :
    ∃ C>0, ∀ N : ℕ, 0<N → (law μ N N).real (badSupportBoards N)≤C*exp (-c*N) := by
  obtain ⟨k,h⟩ := eventually_atTop.mp tail
  refine ⟨K+exp (c*(k+1:ℕ)),by positivity,?_⟩
  intro N pos
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_cases large : k≤n
  · exact (h n large).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)
  apply (measureReal_le_one (μ:=law μ (n+1) (n+1))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (exp_pos _).le)
  rw [←exp_add,one_le_exp_iff]
  have ne : ((n+1:ℕ):ℝ)≤(k+1:ℕ) := by exact_mod_cast (show n+1≤k+1 by omega)
  linarith only [mul_le_mul_of_nonneg_left ne hc.le]

end GameUniqueness.ObservableTieBound
