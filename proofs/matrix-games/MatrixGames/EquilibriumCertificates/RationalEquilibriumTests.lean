import MatrixGames.EquilibriumCertificates.EquilibriumErrorTraces
import MatrixGames.EquilibriumCertificates.PayoffScaleEquivariance
import MatrixGames.EquilibriumCertificates.GatedSampling
import Mathlib.MeasureTheory.Integral.Indicator

/-! Rational board tests determine uniform approximation of every report law. -/
namespace GameUniqueness.EquilibriumCertificates.ReportLottery
open AdaptiveExperiment MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
noncomputable section
variable {n m : ℕ}
abbrev RationalBoard (n m : ℕ) := Fin n → Fin m → ℚ
def realBoard (A : RationalBoard n m) := fun i j => (A i j : ℝ)
def errors (A : Fin n → Fin m → ℝ) (ε : ℝ) : Set (Report n m) :=
  {x | ¬Good A ε x.1 x.2}

theorem measurable_errors (A : Fin n → Fin m → ℝ) (ε : ℝ) : MeasurableSet (errors A ε) :=
  (measurable_good A ε measurable_fst measurable_snd).compl

private theorem closed_boards (x : Report n m) (ε : ℝ) :
    IsClosed {A : Fin n → Fin m → ℝ | Good A ε x.1 x.2} := by
  simp only [Good,Set.setOf_and,Set.setOf_forall]
  refine isClosed_const.inter (isClosed_const.inter ((isClosed_iInter fun i => ?_).inter (isClosed_iInter fun j => ?_)))
  all_goals
    simp only [baseline,rowPay,colPay]; exact isClosed_le (by fun_prop) continuous_const

/-- Approximate from just inside the admissible region. This preserves reports
on a binding inequality and eventually detects every strict violation. -/
theorem rational_approximation (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0<ε) :
    ∃ B : ℕ → RationalBoard n m, ∀ x : Report n m, ∀ᶠ k in atTop,
      x∈errors (realBoard (B k)) ε ↔ x∈errors A ε := by
  let t (k : ℕ) := (1/((k:ℝ)+1))/2
  have tpos k : 0 < t k := by dsimp [t]; positivity
  have tlt k : t k < 1 := by
    have h : 1/((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    dsimp [t]; linarith
  have tlim : Tendsto t atTop (𝓝 0) := by simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2
  let C k := scaleBoard (1-t k) A
  let r k := t k*ε/2
  have rpos k : 0 < r k := div_pos (mul_pos (tpos k) he) (by norm_num)
  have ex (k : ℕ) (i : Fin n) (j : Fin m) :
      ∃ q : ℚ, C k i j-r k < q ∧ (q:ℝ) < C k i j+r k :=
    exists_rat_btwn (by linarith [rpos k])
  choose B hb using ex
  have close k i j : |realBoard (B k) i j-C k i j| ≤ r k := by
    obtain ⟨l,u⟩ := hb k i j
    change |(B k i j:ℝ)-C k i j|≤r k
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have clim (i : Fin n) (j : Fin m) : Tendsto (fun k => C k i j) atTop (𝓝 (A i j)) := by
    simpa [C,scaleBoard] using ((tendsto_const_nhds (x:=(1:ℝ))).sub tlim).mul_const (A i j)
  have rlim : Tendsto r atTop (𝓝 0) := by simpa only [r,zero_mul,zero_div] using (tlim.mul_const ε).div_const 2
  have blim : Tendsto (fun k => realBoard (B k)) atTop (𝓝 A) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g:=fun k => C k i j-r k) (h:=fun k => C k i j+r k)
    · simpa using (clim i j).sub rlim
    · simpa using (clim i j).add rlim
    · exact fun k => (hb k i j).1.le
    · exact fun k => (hb k i j).2.le
  refine ⟨B,fun x => ?_⟩
  by_cases hx : Good A ε x.1 x.2
  · apply Eventually.of_forall; intro k
    have g := (good_scale (sub_pos.mpr (tlt k)) A ε x.1 x.2).mpr hx
    have g' := good_under_entrywise_error g (close k)
    rw [show (1-t k)*ε+2*r k=ε by dsimp [r]; ring] at g'
    simp [errors,hx,g']
  · have ev := blim ((closed_boards x ε).isOpen_compl.mem_nhds hx)
    filter_upwards [ev] with k hk
    exact iff_of_true hk hx

/-- Simultaneous approximation on rational boards suffices, even for arbitrary
atomic report laws. The same approximants work for both measures. -/
theorem uniform_from_rational (μ ν : Measure (Report n m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε γ : ℝ} (he : 0<ε)
    (h : ∀ B : RationalBoard n m, |μ.real (errors (realBoard B) ε)-ν.real (errors (realBoard B) ε)|≤γ)
    (A : Fin n → Fin m → ℝ) : |μ.real (errors A ε)-ν.real (errors A ε)|≤γ := by
  obtain ⟨B,hB⟩ := rational_approximation A he
  have lim (ρ : Measure (Report n m)) [IsFiniteMeasure ρ] :
      Tendsto (fun k => ρ.real (errors (realBoard (B k)) ε)) atTop (𝓝 (ρ.real (errors A ε))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop ρ (fun _ => measurable_errors _ _) hB)
  exact le_of_tendsto' ((lim μ).sub (lim ν)).abs (fun k => h (B k))

end
end GameUniqueness.EquilibriumCertificates.ReportLottery
