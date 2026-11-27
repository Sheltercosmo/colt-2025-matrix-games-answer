import MatrixGames.EquilibriumCertificates.IntegerLatticeReconstruction

/-! # A single private lattice policy transfers an original competitive guarantee -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function BlockContrast UniformSmoothing FiniteExperiment FiniteExperiment.Lattice
open scoped ENNReal NNReal
noncomputable section
variable {n m H : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ} {r h ε δ γ v v' : ℝ}

theorem forward_lattice_charge (P : Rule n m) (cap : before P H) (Hpos : 0<H)
    (ep : 0<η) (xp : 0<ξ) (i : LevelEnvironment n m η ξ) (o : Cell n m→ℝ)
    (hp : 0<h) (rp : 0<r) (small : r<(η:ℝ)) (ε : ℝ) :
    let d := (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))
    let B := (levelGame ep xp o hp rp i).experiment ε
    let p := reconstructedLawOfPlans P o hp H
    let E := admissibleCells (netOracle i.1 ep xp i.2) rp small
    chargeLaw true B H [] Set.univ p≤law E (error P i.1 ε)+d ∧
      chargeLaw false B H [] Set.univ p≤expected P E+H*d := by
  classical
  let G := levelGame ep xp o hp rp i
  let E := netOracle i.1 ep xp i.2
  let F := admissibleCells E rp small
  let μ := jointLaw E r h H
  let p := reconstructedLawOfPlans P o hp H
  let X (z : (Slots n m H→Option ℤ)×GamePlan n m) := lastRecord (planProgram H) H z.2 z.1
  let W (w : JointInput n m H) := (integerInput o h w.1,reconstructedPlan P (integerReconstruction o h H) w.2)
  let tape := fun w : JointInput n m H => restore H (realInputs o h w)
  have rec := realInputs_law o H hp rp E
  have table := joint_integer_law P ep xp i o hp rp ε H
  have money := prefix_comparison P cap Hpos F ε _ (reconstructed_prefix_test E rp small hp o H)
  have mX : Measurable X := lastRecord_m (planProgram H) H
  have integral (err : Bool) : chargeLaw err (G.experiment ε) H [] Set.univ p =
      ∫⁻ w,rawPrice i.1 ε err (X (W w)) ∂μ := by
    exact (direct_table_integral G ε err H p).symm.trans
      (table.lintegral_comp ((rawPrice_m i.1 ε err).comp mX)).symm
  have realError := rec.measure_preimage ((restore_m H) (measurable_error P i.1 ε)).nullMeasurableSet
  have realCost := rec.lintegral_comp ((measurable_count P).comp (restore_m H))
  change chargeLaw true (G.experiment ε) H [] Set.univ p≤_ ∧ chargeLaw false (G.experiment ε) H [] Set.univ p≤_
  rw [integral true,integral false]
  constructor
  · have mBad : MeasurableSet (tape ⁻¹' error P i.1 ε) :=
      ((restore_m H).comp rec.measurable) (measurable_error P i.1 ε)
    calc
      _ ≤ ∫⁻ w,(tape ⁻¹' error P i.1 ε).indicator (fun _ => (1:ℝ≥0∞)) w ∂μ := by
        apply lintegral_mono; intro w
        change (directBad i.1 ε).indicator (fun _ => (1:ℝ≥0∞)) (X (W w)) ≤ _
        by_cases bad : X (W w)∈directBad i.1 ε
        · obtain ⟨x,hx,fail⟩ := bad
          have path := joint_integer_path P o h w
          obtain ⟨first,same⟩ := path.2 x hx
          have wrong : tape w∈error P i.1 ε := ⟨_,first,fun good => fail (same ▸ repair_preserves_good good)⟩
          rw [indicator_of_mem (show w∈tape ⁻¹' error P i.1 ε from wrong)]
          rw [Set.indicator_apply]; split <;> simp
        · rw [Set.indicator_of_not_mem bad]; exact zero_le _
      _ = μ (tape ⁻¹' error P i.1 ε) := by rw [lintegral_indicator mBad]; simp
      _ ≤ _ := realError.le.trans money.1
  · exact (lintegral_mono (fun w => (joint_integer_path P o h w).1)).trans (realCost.le.trans money.2)

/-- A single rule that competes on every real board gives a single feasible
lattice policy with explicit confidence and expected-cost overheads. -/
theorem explicit_lattice_forward (P : Rule n m) (ep : 0<η) (xp : 0<ξ)
    (o : Cell n m→ℝ) (hp : 0<h) (rp : 0<r) (small : r<(η:ℝ))
    (he : 0<ε) (hd : 0≤δ) (gp : 0<γ) (N k : ℕ) (kp : 0<k) (room : N+sweepLength n m k<H)
    (q : ℝ≥0∞) (sweep : 8*(η:ℝ)^2*Real.log (2*n*m/γ) ≤ (k:ℝ)*ε^2)
    (budget : (sweepLength n m k:ℝ≥0∞)≤q*N)
    (safe : globallyCorrect P (sqNN (η:ℝ)) ε δ)
    (cost : ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A (sqNN (η:ℝ))),
      expected P E≤ENNReal.ofReal (v*(pointwise A (sqNN (η:ℝ)) ε δ).toReal))
    (riskFit : (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ))))≤ENNReal.ofReal γ)
    (costFit : ∀ A : Fin n→Fin m→ℝ,let t := (pointwise A (sqNN (η:ℝ)) ε δ).toReal
      (1+q)*ENNReal.ofReal (v*t)+H*((H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*(η:ℝ)))))≤ENNReal.ofReal (v'*t)) :
    feasible (fun i => (levelGame ep xp o hp rp i).experiment ε)
      (fun i => (pointwise i.1 (sqNN (η:ℝ)) ε δ).toReal) H v' (δ+2*γ) := by
  let Q := deadlineSweep P N k
  let c := sqNN (η:ℝ)
  have ep' : 0<(η:ℝ) := by exact_mod_cast ep
  have cp : 0<c := sq_pos_of_pos ep'
  have safeQ := deadlineSweep_global P N kp he hd gp cp (fun B E => (safe B E).2) sweep
  have Upos : 0<sweepLength n m k := by rw [sweepLength_eq]; exact Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) kp
  have cap : before Q H := before_of_stops Q (fun w => ⟨_,room,(deadlineSweep_stops_iff P N k w _).mpr (.inr ⟨by omega,rfl⟩)⟩)
  refine ⟨reconstructedLawOfPlans Q o hp H,fun i => ?_⟩
  let E := admissibleCells (netOracle i.1 ep xp i.2) rp small
  have tr := forward_lattice_charge Q cap (by omega) ep xp i o hp rp small ε
  have costQ := (deadline_expected P N kp q budget E).trans (mul_le_mul_left' (cost i.1 E) _)
  refine ⟨tr.2.trans ((add_le_add_right costQ _).trans (costFit i.1)),?_⟩
  refine tr.1.trans ((add_le_add (safeQ i.1 E).2 riskFit).trans_eq ?_)
  rw [←ENNReal.ofReal_add (by positivity) gp.le]; congr 1; ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
