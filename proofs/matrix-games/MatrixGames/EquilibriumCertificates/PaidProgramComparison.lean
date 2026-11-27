import MatrixGames.EquilibriumCertificates.PaidPlanEvaluation

/-! Comparing actual finite-program records to compact plans, including repair of invalid raw reports. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open FiniteExperiment PaidOracle MeasureTheory Set Finset ReportLottery
open scoped ENNReal
noncomputable section
variable {n m : ℕ} {Y Ω : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Ω]

def binEnvironment (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (A : Fin n→Fin m→ℝ) (ε : ℝ) : PaidOracle.Environment (Cell n m) Y (SimplexReport n m) where
  obs q := ⟨fun y => (ν q).real {y},fun _ => measureReal_nonneg,by
    simpa using sum_measureReal_singleton (μ:=ν q) (s:=(Finset.univ : Finset (Option Y)))⟩
  good := {x | Good A ε x.1.val x.2.val}

def rawScore (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (r : ℕ×Option (Report n m)) : ℝ≥0∞ :=
  if err then (directBad A ε).indicator (fun _ => 1) r else (chargedTime U r:ℕ)
theorem rawScore_m (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) : Measurable (rawScore A ε U err) := by
  cases err
  · have z := (charged_measurable (n:=n) (m:=m) (U:ℝ)).ennreal_ofReal
    simpa [rawScore,charged_cast] using z
  · exact measurable_const.indicator (directBad_m A ε)

theorem section_integral (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (p : Tables n m Y (SimplexReport n m))
    (H : ℕ) :
    let E := binEnvironment ν A ε
    (∫⁻ b,ENNReal.ofReal (feedbackPrice E U err (sampleRecord p H [] b)) ∂blockLaw ν H)=
      ENNReal.ofReal (deterministicCharge E U err p H []) := by
  let E := binEnvironment ν A ε
  change _=ENNReal.ofReal (deterministicCharge E U err p H [])
  rw [←record_expectation E U err ν (fun _ _ => rfl) p H []]
  apply (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite _).symm
  apply Filter.Eventually.of_forall
  intro b
  cases err <;> cases e : (sampleRecord p H [] b).2 <;> simp [feedbackPrice,stopValue,e] <;>
    first | positivity | (split <;> positivity)

theorem simplex_price (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (v : ℕ×Option (SimplexReport n m)) :
    ENNReal.ofReal (feedbackPrice (binEnvironment ν A ε) U err v) =
      rawScore A ε U err (v.1,v.2.map asAnswer) := by
  classical
  rcases v with ⟨t,(_|p)⟩
  · cases err <;> simp [feedbackPrice,stopValue,rawScore,directBad,Set.indicator_apply,chargedTime,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · by_cases valid : Good A ε p.1.val p.2.val <;> cases err <;>
      simp [feedbackPrice,stopValue,rawScore,directBad,Set.indicator_apply,chargedTime,asAnswer,binEnvironment,valid]

theorem repaired_price [NeZero n] [NeZero m]
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (v : ℕ×Option (Report n m)) :
    rawScore A ε U err (v.1,v.2.map (asAnswer ∘ repair))≤rawScore A ε U err v := by
  classical
  rcases v with ⟨t,(_|p)⟩
  · simp [rawScore]
  · rcases p with ⟨v,w⟩
    by_cases valid : Good A ε v w
    · have ok := repair_preserves_good (x:=(v,w)) valid
      cases err <;> simp [rawScore,directBad,Set.indicator_apply,chargedTime,asAnswer,valid,ok]
    · cases err <;> simp [rawScore,directBad,Set.indicator_apply,chargedTime,asAnswer,valid]
      split <;> norm_num

theorem unrepaired_cost (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) [NeZero n] [NeZero m] (v : ℕ×Option (Report n m)) :
    rawScore A ε U false (v.1,v.2.map (asAnswer ∘ repair))=rawScore A ε U false v := by
  rcases v with ⟨t,(_|p)⟩ <;> simp [rawScore,chargedTime]

theorem program_map (P : Program n m Y Ω (Report n m)) [NeZero n] [NeZero m] (z : Ω) (H : ℕ) (b : Blocks n m Y H) :
    sampleRecord (encodeProgram P repair z) H [] b =
     ((lastRecord P H z (flatten b)).1,(lastRecord P H z (flatten b)).2.map repair) := by
  have eq : encodeProgram P repair z = fun h => (encodeProgram P id z h).map (Sum.map id repair) id := by
    funext h; unfold encodeProgram
    rcases P.choose h.length (z,asPath h) with ((_ | x) | q) <;> rfl
  rw [eq,map_record]
  exact (congrArg (fun r : ℕ×Option (Report n m) => (r.1,r.2.map repair)) (read_program P z H b)).symm

theorem decoded_integral (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (H : ℕ) (p : Tables n m Y (SimplexReport n m)) :
    let E := binEnvironment ν A ε
    let P := decodeProgram (Y:=Y) (asAnswer (n:=n) (m:=m))
      ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
    (∫⁻ b,rawScore A ε U err (lastRecord P H p b) ∂Measure.pi fun t : Slots n m H => ν t.2) =
      ENNReal.ofReal (deterministicCharge E U err p H []) := by
  dsimp only
  rw [←section_integral ν A ε U err p H,←(flatten_law ν H).lintegral_comp (measurable_of_countable _)]
  apply lintegral_congr; intro b
  rw [show flatten b=(fun i => b i.1 i.2) from rfl,read_plan]
  exact (simplex_price ν A ε U err _).symm

theorem encoded_integral [NeZero n] [NeZero m] (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (err : Bool) (H : ℕ) (P : Program n m Y Ω (Report n m)) (z : Ω) :
    let E := binEnvironment ν A ε
    ENNReal.ofReal (deterministicCharge E U err (encodeProgram P repair z) H []) ≤
      ∫⁻ b,rawScore A ε U err (lastRecord P H z b) ∂Measure.pi fun t : Slots n m H => ν t.2 := by
  dsimp only
  rw [←section_integral ν A ε U err _ H,←(flatten_law ν H).lintegral_comp (measurable_of_countable _)]
  apply lintegral_mono; intro b
  dsimp only
  rw [program_map,simplex_price]
  simpa only [Option.map_map] using repaired_price A ε U err (lastRecord P H z (flatten b))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
