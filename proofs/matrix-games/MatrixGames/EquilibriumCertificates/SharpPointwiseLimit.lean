import MatrixGames.EquilibriumCertificates.SharpExpectedLower
import MatrixGames.EquilibriumCertificates.SharpPointwiseUpper
import MatrixGames.EquilibriumCertificates.UniversalDesignCharacteristic
import MatrixGames.EquilibriumCertificates.DualObservationExperiment

/-! # The exact high-confidence coefficient of pointwise learning

For a fixed finite game, the least expected number of queries among all
globally correct rules, divided by log inverse confidence, converges to the
optimized statistical design time. The largest limiting coefficient over
boards of a given shape is attained by every constant board. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open Real Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

private theorem sharp_upper_ratio (A : Fin n → Fin m → ℝ) {ε v : ℝ} {c : ℝ≥0}
    (hc : 0<c) (he : 0<ε) (hv : (designCharacteristic A ε (sqrt c)).toReal<v) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, (pointwise A c ε δ).toReal/log (1/δ)<v := by
  obtain ⟨b,hb,bv⟩ := exists_between hv
  have bp := ENNReal.toReal_nonneg.trans_lt hb
  have hfin := characteristic_ne_top A he (sqrt c)
  have eb : designCharacteristic A ε (sqrt c)<ENNReal.ofReal b := calc
    _ = ENNReal.ofReal (designCharacteristic A ε (sqrt c)).toReal := (ENNReal.ofReal_toReal hfin).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff bp).mpr hb
  have go : Tendsto (fun δ : ℝ => log (1/δ)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [go.eventually (eventual_upper_of_characteristic he hc eb),
    self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ))≤_)] with δ upper dp small
  change 0<δ at dp
  have lp := log_pos ((lt_div_iff₀ dp).mpr (show 1*δ<1 by simpa using small))
  have eq : exp (-log (1/δ))=δ := by rw [exp_neg,exp_log (by positivity)]; simp
  rw [eq] at upper
  apply lt_of_le_of_lt _ bv
  apply (div_le_iff₀ lp).mpr
  simpa only [ENNReal.toReal_ofReal (mul_nonneg bp.le lp.le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top upper

/-- For every fixed board the optimal expected sampling cost has an exact
leading coefficient. The infimum is over rules that work on every board and
every admissible sub-Gaussian noise law. -/
theorem sharp_pointwise_limit (A : Fin n → Fin m → ℝ) {ε : ℝ} {c : ℝ≥0}
    (hc : 0<c) (he : 0<ε) :
    Tendsto (fun δ : ℝ => (pointwise A c ε δ).toReal/log (1/δ)) (𝓝[>] 0)
      (𝓝 (designCharacteristic A ε (sqrt c)).toReal) :=
  tendsto_order.mpr ⟨fun _ h => sharp_expected_lower_strict A hc he h,fun _ h => sharp_upper_ratio A hc he h⟩

/-- Every rectangular board with at least one genuine choice has a strictly
positive, finite limiting coefficient. This also covers games with a single
action on exactly one side. -/
theorem sharp_coefficient_positive_finite (A : Fin n → Fin m → ℝ) {ε : ℝ} {c : ℝ≥0}
    (hc : 0<c) (he : 0<ε) (choice : Nontrivial (Fin n) ∨ Nontrivial (Fin m)) :
    0<designCharacteristic A ε (sqrt c) ∧ designCharacteristic A ε (sqrt c)≠⊤ := by
  have sp : 0<sqrt (c:ℝ) := sqrt_pos.mpr (by exact_mod_cast hc)
  refine ⟨?_,characteristic_ne_top A he _⟩
  rcases choice with nh|mh
  · letI := nh
    exact characteristic_pos A he sp
  · letI := mh
    have lim := sharp_pointwise_limit (dual A) hc he
    simp only [pointwise_dual] at lim
    have eq := tendsto_nhds_unique (sharp_pointwise_limit A hc he) lim
    exact ENNReal.toReal_pos_iff.mp (eq.symm ▸
      ENNReal.toReal_pos (characteristic_pos (dual A) he sp).ne' (characteristic_ne_top (dual A) he _)) |>.1

private theorem coefficient_nonneg (n m : ℕ) [NeZero n] {ε : ℝ} (c : ℝ≥0) :
    0 ≤ 2*(c:ℝ)*max ((n:ℝ)-1) ((m:ℝ)-1)/ε^2 := by
  have nn : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have km : 0≤max ((n:ℝ)-1) ((m:ℝ)-1) := (sub_nonneg.mpr nn).trans (le_max_left _ _)
  positivity

theorem constant_sharp_pointwise_limit (n m : ℕ) [NeZero n] [NeZero m] (v : ℝ) {ε : ℝ} {c : ℝ≥0}
    (hc : 0<c) (he : 0<ε) :
    Tendsto (fun δ : ℝ => (pointwise (fun (_ : Fin n) (_ : Fin m) => v) c ε δ).toReal/log (1/δ))
      (𝓝[>] 0) (𝓝 (2*(c:ℝ)*max ((n:ℝ)-1) ((m:ℝ)-1)/ε^2)) := by
  have sqc : (sqrt (c:ℝ))^2=(c:ℝ) := Real.sq_sqrt c.2
  simpa only [constant_design_characteristic (Fin n) (Fin m) v _ he,Fintype.card_fin,
    sqc,ENNReal.toReal_ofReal (coefficient_nonneg n m c)] using
    sharp_pointwise_limit (fun (_ : Fin n) (_ : Fin m) => v) hc he

/-- The greatest attainable high-confidence slope across fixed boards of size
$n$ by $m$ is exactly $2c\max(n-1,m-1)/\epsilon^2$. -/
theorem greatest_pointwise_limit (n m : ℕ) [NeZero n] [NeZero m] {ε : ℝ} {c : ℝ≥0}
    (hc : 0<c) (he : 0<ε) :
    IsGreatest {v : ℝ | ∃ A : Fin n → Fin m → ℝ,
      Tendsto (fun δ : ℝ => (pointwise A c ε δ).toReal/log (1/δ)) (𝓝[>] 0) (𝓝 v)}
      (2*(c:ℝ)*max ((n:ℝ)-1) ((m:ℝ)-1)/ε^2) := by
  refine ⟨⟨fun _ _ => 0,constant_sharp_pointwise_limit n m 0 hc he⟩,?_⟩
  rintro v ⟨A,limit⟩
  rw [tendsto_nhds_unique limit (sharp_pointwise_limit A hc he)]
  have ub := universal_design_characteristic A he (sqrt c)
  have sqc : (sqrt (c:ℝ))^2=(c:ℝ) := Real.sq_sqrt c.2
  simpa only [Fintype.card_fin,sqc,ENNReal.toReal_ofReal (coefficient_nonneg n m c)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top ub

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
