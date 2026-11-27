import MatrixGames.EquilibriumCertificates.StrategyEnergy

/-! The geometric certificate on a square random game. The probability is over the
original iid board, and the cost bound holds for every strict answer on that board. -/

namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators ENNReal Topology
open Real Filter MeasureTheory Residual ActualSupport ActualDeletion

private theorem row_precision_le_total {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (η : ℝ) (diffuse : ∀ i, x.p i ≤ 1/2) :
    η^2 * (∑ i, (1-x.p i)^2 / (rowSlack A ε x.p x.q i)^2) ≤ (precision η x).toReal := by
  classical
  have hpos : 0 ≤ (∑ j, if x.q j < 1 then (1-x.q j)^2 / (colSlack A ε x.p x.q j)^2 else 0) := by
    apply Finset.sum_nonneg; intro j _; split <;> positivity
  have hh (i) : x.p i < 1 := lt_of_le_of_lt (diffuse i) (by norm_num)
  simp only [precision, if_pos, hh]
  rw [ENNReal.toReal_ofReal (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg η) hpos]

private theorem cost_of_energy {N : ℕ} (hN : (32:ℝ) ≤ N) {A : Fin N → Fin N → ℝ}
    {ε η : ℝ} (he : 0 < ε) (x : StrictAnswer A ε)
    (hen : (N:ℝ) * energy x.p ≤ 8) :
    (N:ℝ)^2 / 8 ≤ footprint x ∧ η^2 * N / (32 * ε^2) ≤ (precision η x).toReal := by
  have npos : (0:ℝ) < N := by linarith
  have e0 : 0 ≤ energy x.p := Finset.sum_nonneg fun i _ => sq_nonneg _
  have een : energy x.p ≤ 8/N := (le_div_iff₀ npos).mpr (by linarith)
  have diffuse (i) : x.p i ≤ 1/2 := by
    have a : x.p i ^2 ≤ energy x.p :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x.p j)) (Finset.mem_univ i)
    have d : 8/(N:ℝ) ≤ 1/4 := (div_le_iff₀ npos).mpr (by linarith)
    nlinarith [a.trans (een.trans d)]
  constructor
  · have mass := energy_support x.p x.rowStrategy
    have h2 := mul_le_mul_of_nonneg_right mass npos.le
    have h3 := mul_le_mul_of_nonneg_left hen (show 0 ≤ ((support x.p).card : ℝ) by positivity)
    have hnK : N * (support x.p).card ≤ footprint x := by
      simp [footprint,cellCount]
    have hcast : (N:ℝ) * (support x.p).card ≤ footprint x := by exact_mod_cast hnK
    nlinarith only [h2,h3,hcast]
  · let S := ∑ i, (1-x.p i)^2 / (rowSlack A ε x.p x.q i)^2
    have s0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
    have inv : 1 ≤ 4*ε^2*energy x.p*S := energy_times_row_precision x he diffuse
    have lhs := mul_le_mul_of_nonneg_right inv npos.le
    have rhs := mul_le_mul_of_nonneg_right hen (show 0 ≤ 4*ε^2*S by positivity)
    have nbound : (N:ℝ) ≤ 32*ε^2*S := by nlinarith only [lhs,rhs]
    have q := mul_le_mul_of_nonneg_left nbound (sq_nonneg η)
    apply le_trans _ (row_precision_le_total x η diffuse)
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [q]

/-- Uniform lower certificate bound for symmetric iid finite-variance entries. Both
inequalities concern the same strategy pair. No probability over sampling algorithms
occurs in this statement. The index n+1 keeps the simplices nonempty. -/
theorem random_board_certificate_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0 < σ)
    (var : (∫ x : ℝ, x^2 ∂μ) = σ^2) (ε : ℕ → ℝ) (η : ℝ)
    (hε : ∀ n, 0 < ε n)
    (rate : Tendsto (fun N : ℕ => ε N * sqrt N) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
      {z | ∃ x : StrictAnswer (readBoard z) (ε (n+1)),
        ¬ ((((n+1:ℕ):ℝ)^2/8 ≤ (footprint x : ℝ)) ∧
          η^2 * (n+1:ℕ) / (32*(ε (n+1))^2) ≤ (precision η x).toReal)}) atTop (𝓝 0) := by
  have dr : Tendsto (fun N : ℕ => (2 * ε N) * sqrt N) atTop (𝓝 0) := by
    simpa [mul_assoc] using rate.const_mul 2
  have lawbd := NearOptimalStrategy.vanishing_slack_energy μ sym h₂ σ hσ var
    (fun N => 2 * ε N) dr 1 (by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ lawbd
  filter_upwards [eventually_ge_atTop (32:ℕ)] with n hn
  letI : IsProbabilityMeasure (law μ (n+1) (n+1)) := by unfold law; infer_instance
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro z ⟨x,hx⟩
  have hn' : (32:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (show 32 ≤ n+1 by omega)
  have henergy : 8 < ((n+1:ℕ):ℝ)*energy x.p := lt_of_not_ge (fun h =>
    hx (cost_of_energy hn' (hε (n+1)) x h))
  exact ⟨x.p, Or.inl (security_of_good (strict_good x (hε _).le)).1, by
    have := Real.pi_lt_four
    exact (show (1:ℝ) ≤ ((n+1:ℕ):ℝ)*energy x.p - π by linarith).trans (le_abs_self _)⟩

/-- Any exact saddle has the same dimension-wise upper bounds on its footprint
and precision charge. The saddle may be chosen after observing the board. -/
theorem saddle_cost_bounds {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → ℝ} {ε v : ℝ} (he : 0 < ε) (η : ℝ) (x : StrictAnswer A ε)
    (hp : RowOptimalAt A v x.p) (hq : ColOptimalAt A v x.q) :
    footprint x ≤ Fintype.card R * Fintype.card C ∧ precision η x ≤ ENNReal.ofReal
      (η^2 * ((Fintype.card R:ℝ) + Fintype.card C) / ε^2) := by
  classical
  have eqv : baseline A x.p x.q = v := saddle_baseline hp hq
  have row (i) : ε ≤ rowSlack A ε x.p x.q i := by
    rw [rowSlack, eqv]
    have hi : rowPay A x.q i ≤ v := hq.2 i
    linarith
  have col (j) : ε ≤ colSlack A ε x.p x.q j := by
    rw [colSlack, eqv]
    have hj : v ≤ colPay A x.p j := hp.2 j
    linarith
  have term (w s : ℝ) (hw : 0 ≤ w) (hs : ε ≤ s) :
      (if w < 1 then (1-w)^2/s^2 else 0) ≤ 1/ε^2 := by
    split
    · rename_i hs'
      apply (div_le_div_iff₀ (sq_pos_of_pos (he.trans_le hs)) (sq_pos_of_pos he)).mpr
      have hn : (1-w)^2 ≤ 1 := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hs'.le)]
      have ht := mul_le_mul_of_nonneg_right hn (sq_nonneg ε)
      nlinarith [sq_le_sq' (by linarith : -s ≤ ε) hs]
    · positivity
  constructor
  · have h := cellCount_mono (Finset.card_le_univ (support x.p)) (Finset.card_le_univ (support x.q))
      (le_refl (Fintype.card R)) (le_refl (Fintype.card C))
    simpa [footprint, cellCount, Nat.mul_comm] using h
  · change precision η x ≤ _
    apply ENNReal.ofReal_le_ofReal
    have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term (x.p i) _ (hp.1.1 _) (row i))
    have c := Finset.sum_le_sum (s := Finset.univ) (fun j _ => term (x.q j) _ (hq.1.1 _) (col j))
    have both := mul_le_mul_of_nonneg_left (add_le_add r c) (sq_nonneg η)
    simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, add_mul, mul_add, mul_assoc] using both

theorem selected_cost_bounds {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (A : R → C → ℝ) {ε : ℝ} (he : 0 < ε) (η : ℝ) :
    footprint (selectedStrict A he) ≤ Fintype.card R * Fintype.card C ∧
    precision η (selectedStrict A he) ≤ ENNReal.ofReal
      (η^2 * ((Fintype.card R:ℝ) + Fintype.card C) / ε^2) :=
  saddle_cost_bounds he η _ (Selector.optimal A).1 (Selector.optimal A).2

noncomputable def certificateEnvelope {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (ε η : ℝ) (L : ℝ≥0∞) :=
  ⨅ x : StrictAnswer A ε, (footprint x : ℝ≥0∞) + L * precision η x

/-- The whole envelope lies between two explicit lines at once, at all
finite positive confidence scales (in fact at every extended nonnegative scale). -/
theorem random_board_certificate_envelope (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0 < σ)
    (var : (∫ x : ℝ, x^2 ∂μ) = σ^2) (ε : ℕ → ℝ) (η : ℝ)
    (hε : ∀ n, 0 < ε n) (rate : Tendsto (fun N : ℕ => ε N * sqrt N) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z |
      ∃ L : ℝ≥0∞, let N := n+1
        ¬ (ENNReal.ofReal ((N:ℝ)^2/8) + L * ENNReal.ofReal (η^2*N/(32*(ε N)^2))
              ≤ certificateEnvelope (readBoard z) (ε N) η L ∧
           certificateEnvelope (readBoard z) (ε N) η L ≤
              (N*N:ℕ) + L * ENNReal.ofReal (η^2*((N:ℝ)+N)/(ε N)^2))}) atTop (𝓝 0) := by
  have h := random_board_certificate_lower μ sym h₂ σ hσ var ε η hε rate
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ h
  apply Eventually.of_forall
  intro n
  letI : IsProbabilityMeasure (law μ (n+1) (n+1)) := by unfold law; infer_instance
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro z ⟨L,bad⟩
  by_contra hall
  apply bad
  constructor
  · apply le_iInf
    intro x
    have hh : ((n+1:ℕ):ℝ)^2/8 ≤ (footprint x:ℝ) ∧
        η^2*(n+1:ℕ)/(32*(ε (n+1))^2) ≤ (precision η x).toReal :=
      not_not.mp (fun bad => hall ⟨x,bad⟩)
    refine add_le_add ?_ (mul_le_mul_left' ?_ L)
    · simpa using ENNReal.ofReal_le_ofReal hh.1
    · exact (ENNReal.ofReal_le_ofReal hh.2).trans ENNReal.ofReal_toReal_le
  · let x := selectedStrict (readBoard z) (hε (n+1))
    have hx := selected_cost_bounds (readBoard z) (hε (n+1)) η
    refine (iInf_le _ x).trans (add_le_add ?_ (mul_le_mul_left' ?_ L))
    · exact_mod_cast (show footprint x ≤ (n+1)*(n+1) by simpa [x] using hx.1)
    · simpa [x] using hx.2

end GameUniqueness.EquilibriumCertificates
