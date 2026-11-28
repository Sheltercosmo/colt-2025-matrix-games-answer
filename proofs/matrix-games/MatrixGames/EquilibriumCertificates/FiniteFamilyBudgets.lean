import MatrixGames.EquilibriumCertificates.CompetitiveCostCalibration
import MatrixGames.EquilibriumCertificates.FiniteExperimentSeparation

/-! # Finite families of target budgets

A budget belongs to a closed convex upper set of finite cost vectors precisely
when it passes every test by a probability vector on the target family.
Upperness allows unbounded costs and ensures every separating price is
nonnegative. The result applies to the closure of an attainable upper region.
-/

namespace GameUniqueness.EquilibriumCertificates.FiniteFamilyBudgets

open Set Finset
open scoped BigOperators
open FiniteExperiment (price)

variable {I : Type*} [Fintype I]

/-- An impossible budget has a single prior whose weighted average separates
the budget by a strictly positive margin from all jointly attainable points. -/
theorem prior_of_budget_outside {K : Set (I → ℝ)} (hne : K.Nonempty)
    (conv : Convex ℝ K) (closed : IsClosed K) (upper : IsUpperSet K)
    {b : I → ℝ} (outside : b ∉ K) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∃ t : ℝ, price w b < t ∧ ∀ x ∈ K, t < price w x := by
  classical
  obtain ⟨f, u, fb, sep⟩ := geometric_hahn_banach_point_closed conv closed outside
  let e (i : I) : I → ℝ := Pi.single i 1
  let a (i : I) := f (e i)
  have rep (x : I → ℝ) : price a x = f x := by
    have decomp : x = ∑ i, x i • e i := by
      funext j
      simp [e, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    calc
      price a x = ∑ i, f (x i • e i) := by simp only [price, a, map_smul, smul_eq_mul, mul_comm]
      _ = f x := by rw [← map_sum, ← decomp]
  obtain ⟨x₀, hx₀⟩ := hne
  have xpos := sep x₀ hx₀
  have nonneg (i : I) : 0 ≤ a i := by
    by_contra! neg
    let r := (f x₀ - u + 1) / (-a i)
    have rp : 0 ≤ r := div_nonneg (by linarith) (neg_nonneg.mpr neg.le)
    have above : x₀ ≤ x₀ + r • e i := by
      intro j
      have ej : 0 ≤ e i j := by
        by_cases h : j=i
        · subst j; simp [e]
        · simp [e, Pi.single_eq_of_ne h]
      change x₀ j ≤ x₀ j + r * e i j
      exact le_add_of_nonneg_right (mul_nonneg rp ej)
    have high := sep _ (upper above hx₀)
    rw [map_add, map_smul] at high
    change u < f x₀ + r * a i at high
    have cancel : r * (-a i) = f x₀ - u + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr neg.ne)
    linarith
  have nonzero : ∃ i, 0 < a i := by
    by_contra! h
    have az : ∀ i, a i = 0 := fun i => le_antisymm (h i) (nonneg i)
    rw [← rep b, price] at fb
    rw [← rep x₀, price] at xpos
    simp only [az, zero_mul, Finset.sum_const_zero] at fb xpos
    exact (lt_asymm fb xpos)
  let A := ∑ i, a i
  have pos : 0 < A := Finset.sum_pos' (fun i _ => nonneg i) (by
    obtain ⟨i, hi⟩ := nonzero
    exact ⟨i, Finset.mem_univ i, hi⟩)
  let w := fun i => a i / A
  have normed (x : I → ℝ) : price w x = f x / A := by
    rw [← rep x]
    simp only [price, w, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨w, fun i => div_nonneg (nonneg i) pos.le, ?_, u/A, ?_, ?_⟩
  · change (∑ i, a i/A) = 1
    rw [← Finset.sum_div, div_self pos.ne']
  · rw [normed]; exact div_lt_div_of_pos_right fb pos
  · intro x hx
    rw [normed]; exact div_lt_div_of_pos_right (sep x hx) pos

/-- Finite, nonnegative costs make each scalar infimum a real number. -/
theorem budget_membership {K : Set (I → ℝ)} (hne : K.Nonempty)
    (conv : Convex ℝ K) (closed : IsClosed K) (upper : IsUpperSet K)
    (cost_nonneg : ∀ x ∈ K, ∀ i, 0 ≤ x i) (b : I → ℝ) :
    b ∈ K ↔ ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      sInf (price w '' K) ≤ price w b := by
  constructor
  · intro hb w hw _
    apply csInf_le _ (mem_image_of_mem _ hb)
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (cost_nonneg x hx i)
  · intro all
    by_contra outside
    obtain ⟨w, hp, total, t, gap, lower⟩ := prior_of_budget_outside hne conv closed upper outside
    have bound : t ≤ sInf (price w '' K) := le_csInf (hne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (lower x hx).le)
    exact (not_lt_of_ge (bound.trans (all w hp total))) gap

omit [Fintype I] in
/-- Translating by a nonnegative vector preserves an upper region and its closure. -/
private theorem upper_closure {K : Set (I → ℝ)} (upper : IsUpperSet K) :
    IsUpperSet (closure K) := by
  intro x y hxy hx
  let shift := fun z : I → ℝ => z + (y-x)
  have maps : MapsTo shift K K := by
    intro z hz
    apply upper (b := shift z) _ hz
    intro i
    change z i ≤ z i + (y i - x i)
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hxy i))
  have h := maps.closure (continuous_id.add continuous_const) hx
  simpa [shift] using h

/-- Passing all prior tests with arbitrarily small positive slack is equivalent to
joint feasibility up to closure. Each test uses actual points of the original region. -/
theorem closure_budget_tests {K : Set (I → ℝ)} (hne : K.Nonempty)
    (conv : Convex ℝ K) (upper : IsUpperSet K) (b : I → ℝ) :
    b ∈ closure K ↔ ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∀ γ : ℝ, 0 < γ → ∃ x ∈ K, price w x < price w b + γ := by
  constructor
  · intro hb w _ _ γ hγ
    by_contra! fail
    have hclosed : IsClosed {x : I → ℝ | price w b + γ ≤ price w x} := by
      apply isClosed_le continuous_const
      unfold price
      fun_prop
    have hle : price w b + γ ≤ price w b := closure_minimal fail hclosed hb
    linarith
  · intro test
    by_contra outside
    obtain ⟨w, hp, total, t, gap, lower⟩ :=
      prior_of_budget_outside (hne.mono subset_closure) conv.closure isClosed_closure
        (upper_closure upper) outside
    obtain ⟨x, hx, pass⟩ := test w hp total _ (sub_pos.mpr gap)
    have lo := lower x (subset_closure hx)
    linarith

end GameUniqueness.EquilibriumCertificates.FiniteFamilyBudgets

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteFamily

open Set
open scoped NNReal ENNReal

variable {n m : ℕ} {I : Type*}

/-- A single globally correct policy meets every component of a finite real
budget uniformly in the cell laws at the corresponding target board. -/
def budgets (A : I → Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) : Set (I → ℝ) :=
  {b | (∀ i, 0 ≤ b i) ∧ ∃ P : Rule n m, globallyCorrect P c ε δ ∧
    ∀ i (E : CellLaws (A i) c), expected P E ≤ ENNReal.ofReal (b i)}

theorem budget_nonneg {A : I → Fin n → Fin m → ℝ} {c : ℝ≥0} {ε δ : ℝ}
    {b : I → ℝ} (hb : b ∈ budgets A c ε δ) (i : I) : 0 ≤ b i := hb.1 i

theorem upper_budgets (A : I → Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) :
    IsUpperSet (budgets A c ε δ) := by
  intro b d hbd hb
  obtain ⟨hn, P, safe, cost⟩ := hb
  exact ⟨fun i => (hn i).trans (hbd i), P, safe,
    fun i E => (cost i E).trans (ENNReal.ofReal_le_ofReal (hbd i))⟩

/-- Implement a convex combination by splitting the policy's private seed.
The same mixture rule is used for every board and every admissible noise law. -/
theorem convex_budgets (A : I → Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ)
    (hd : 0 ≤ δ) : Convex ℝ (budgets A c ε δ) := by
  intro x hx y hy a b ha hb total
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst a
    have : b = 1 := by simpa using total
    simpa [this] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst b
    have : a = 1 := by simpa using total
    simpa [this] using hx
  have a1 : a < 1 := by linarith
  have comp : 1-a = b := by linarith
  obtain ⟨xn, P, ps, pc⟩ := hx
  obtain ⟨yn, Q, qs, qc⟩ := hy
  have valid := mixed_global ps qs hd hd ha0 a1
  rw [show a*δ+(1-a)*δ=δ by ring] at valid
  refine ⟨fun i => add_nonneg (mul_nonneg ha (xn i)) (mul_nonneg hb (yn i)),
    mixRule a P Q, valid, ?_⟩
  intro i E
  change expected (mixRule a P Q) E ≤ ENNReal.ofReal (a*x i + b*y i)
  rw [mixed_expected _ _ ha0 a1, comp,
    ENNReal.ofReal_add (mul_nonneg ha (xn i)) (mul_nonneg hb (yn i)),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  exact add_le_add (mul_le_mul_left' (pc i E) _) (mul_le_mul_left' (qc i E) _)

/-- The uniform fallback supplies a finite budget for any family of boards. -/
theorem nonempty_budgets [NeZero n] [NeZero m] (A : I → Fin n → Fin m → ℝ)
    {c : ℝ≥0} {ε δ : ℝ} (hc : 0 < c) (he : 0 < ε) (hd : 0 < δ) :
    (budgets A c ε δ).Nonempty := by
  obtain ⟨P, U, un, valid, cost⟩ := fixed_cost_backup (n:=n) (m:=m) hc he
    (show 0 < 2*δ by positivity)
  rw [show 2*δ/2=δ by ring] at valid
  exact ⟨fun _ => U, fun _ => un, P, valid, fun i E => cost (A i) E⟩

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteFamily

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteFamily

open Set
open scoped NNReal ENNReal BigOperators
open FiniteExperiment (price)
variable {I : Type*} [Fintype I] {n m : ℕ} [NeZero n] [NeZero m]

/-- Worst expected cost at one target, over all admissible fixed cell laws. -/
noncomputable def worstAt (P : Rule n m) (A : Fin n → Fin m → ℝ) (c : ℝ≥0) : ℝ≥0∞ :=
  ⨆ E : CellLaws A c, expected P E

/-- A finite-family budget is jointly achievable up to closure exactly when
every prior on the targets can achieve the weighted budget to arbitrary
accuracy. All competitor rules are globally correct; costs are finite at
every listed target and take the worst admissible noise law separately there. -/
theorem joint_budget_iff_prior (A : I → Fin n → Fin m → ℝ) {c : ℝ≥0} {ε δ : ℝ}
    (hc : 0 < c) (he : 0 < ε) (hd : 0 < δ) (b : I → ℝ) :
    b ∈ closure (budgets A c ε δ) ↔
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        ∀ γ : ℝ, 0 < γ → ∃ P : Rule n m, globallyCorrect P c ε δ ∧
          (∀ i, worstAt P (A i) c ≠ ⊤) ∧
          price w (fun i => (worstAt P (A i) c).toReal) < price w b + γ := by
  rw [FiniteFamilyBudgets.closure_budget_tests (nonempty_budgets A hc he hd)
    (convex_budgets A c ε δ hd.le) (upper_budgets A c ε δ)]
  constructor
  · intro tests w hw total γ hp
    obtain ⟨x, ⟨xn, P, safe, bound⟩, cheap⟩ := tests w hw total γ hp
    have caps (i : I) : worstAt P (A i) c ≤ ENNReal.ofReal (x i) :=
      iSup_le (bound i)
    refine ⟨P, safe, fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (caps i), ?_⟩
    apply lt_of_le_of_lt _ cheap
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    simpa [ENNReal.toReal_ofReal (xn i)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (caps i)
  · intro tests w hw total γ hp
    obtain ⟨P, safe, finite, cheap⟩ := tests w hw total γ hp
    refine ⟨fun i => (worstAt P (A i) c).toReal, ⟨fun _ => ENNReal.toReal_nonneg, P, safe, ?_⟩, cheap⟩
    intro i E
    rw [ENNReal.ofReal_toReal (finite i)]
    exact le_iSup (fun E : CellLaws (A i) c => expected P E) E

/-- On the left one policy must meet every target budget for the chosen slack.
On the right the policy may also depend on the prior. Both sides take the worst
cell laws separately at each target and require finite costs there. -/
theorem common_policy_to_slack_iff_prior (A : I → Fin n → Fin m → ℝ) {c : ℝ≥0} {ε δ : ℝ}
    (hc : 0 < c) (he : 0 < ε) (hd : 0 < δ) (b : I → ℝ) :
    (∀ s : ℝ, 0 < s → ∃ P : Rule n m, globallyCorrect P c ε δ ∧
      ∀ i, worstAt P (A i) c ≠ ⊤ ∧ (worstAt P (A i) c).toReal ≤ b i + s) ↔
    ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∀ γ : ℝ, 0 < γ → ∃ P : Rule n m, globallyCorrect P c ε δ ∧
        (∀ i, worstAt P (A i) c ≠ ⊤) ∧
        price w (fun i => (worstAt P (A i) c).toReal) < price w b + γ := by
  rw [← joint_budget_iff_prior A hc he hd b, Metric.mem_closure_iff]
  constructor
  · intro common s hs
    obtain ⟨P, safe, cost⟩ := common (s/2) (half_pos hs)
    let x := fun i => b i + s/2
    refine ⟨x, ⟨fun i => ENNReal.toReal_nonneg.trans (cost i).2, P, safe, ?_⟩,
      (dist_pi_lt_iff hs).2 ?_⟩
    · intro i E
      calc
        expected P E ≤ worstAt P (A i) c := le_iSup (fun E : CellLaws (A i) c => expected P E) E
        _ = ENNReal.ofReal (worstAt P (A i) c).toReal := (ENNReal.ofReal_toReal (cost i).1).symm
        _ ≤ ENNReal.ofReal (x i) := ENNReal.ofReal_le_ofReal (cost i).2
    · intro i
      rw [Real.dist_eq, abs_lt]
      dsimp [x]
      constructor <;> linarith
  · intro near s hs
    obtain ⟨x, ⟨xn, P, safe, bound⟩, close⟩ := near s hs
    refine ⟨P, safe, fun i => ?_⟩
    have cap : worstAt P (A i) c ≤ ENNReal.ofReal (x i) := iSup_le (bound i)
    have coord := (dist_pi_lt_iff hs).1 close i
    rw [Real.dist_eq, abs_lt] at coord
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top cap, ?_⟩
    have realCap := ENNReal.toReal_mono ENNReal.ofReal_ne_top cap
    rw [ENNReal.toReal_ofReal (xn i)] at realCap
    linarith [coord.1]

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteFamily
