import MatrixGames.EquilibriumCertificates.LatticeSamplingLaw

/-! # Query counts and wrong reports on an independent integer-valued table -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Topology Function FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m : ℕ}

def sampleRecord (p : GamePlan n m) : (k : ℕ)→GameHistory n m→(Fin k→BinRow n m)→ℕ×Option (SimplexReport n m)
  | 0,_,_ => (0,none)
  | k+1,h,b =>
    match p h with
    | .inl x => (0,some x)
    | .inr q =>
      let z := sampleRecord p k (h++[(q,b 0 q)]) (fun j => b j.succ)
      (z.1+1,z.2)

def recordPrice (E : BinEnvironment n m) (err : Bool) (v : ℕ×Option (SimplexReport n m)) : ℝ≥0∞ := by
  classical
  exact if err then v.2.elim 0 (fun x => if x∈E.good then 0 else 1) else v.1

theorem play_from_table (p : GamePlan n m) (z : Input n m ℤ) (k : ℕ)
    (h : GameHistory n m) (b : Fin k→BinRow n m)
    (obs : ∀ (i : Fin k) a,z (h.length+i.val) a=some (b i a)) :
    play p z k h=((sampleRecord p k h b).1+h.length,(sampleRecord p k h b).2.map asAnswer) := by
  induction k generalizing h with
  | zero => simp [play,sampleRecord]
  | succ k ih =>
    rw [play,sampleRecord]
    cases act : p h with
    | inl o => simp
    | inr q =>
      have now := obs 0 q
      simp only [Fin.val_zero,Nat.add_zero] at now
      simp only [now]
      have hnext : ∀ (i : Fin k) a,z ((h++[(q,b 0 q)]).length+i.val) a=some (b i.succ a) := by
        intro i a; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using obs i.succ a
      rw [ih _ _ hnext]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem sample_price_integral (E : BinEnvironment n m) (err : Bool) (p : GamePlan n m)
    (k : ℕ) (h : GameHistory n m) :
    (∫⁻ b,recordPrice E err (sampleRecord p k h b) ∂binBlocks E k) = deterministicCharge err E p k h := by
  classical
  induction k generalizing h with
  | zero => cases err <;> simp [sampleRecord,recordPrice,deterministicCharge]
  | succ k ih =>
    cases act : p h with
    | inl o =>
      by_cases good : o∈E.good <;> cases err <;> simp [sampleRecord,recordPrice,deterministicCharge,act,good]
    | inr q =>
      let f := fun z : ℤ×(Fin k→BinRow n m) => recordPrice E err (sampleRecord p k (h++[(q,z.1)]) z.2)
      have fresh := fresh_bin_integral E k q f (measurable_of_countable f)
      change (∫⁻ b,f (b 0 q,fun j => b j.succ) ∂binBlocks E (k+1))=_ at fresh
      have sum : (∑ y∈E.bins q, (E.prob q y:ℝ≥0∞)*∫⁻ b,f (y,b) ∂binBlocks E k) =
          ∑ y∈E.bins q,(E.prob q y:ℝ≥0∞)*deterministicCharge err E p k (h++[(q,y)]) := by
        apply sum_congr rfl; intro y _; exact congrArg ((E.prob q y:ℝ≥0∞)*·) (ih (h++[(q,y)]))
      have expression (b : Fin (k+1)→BinRow n m) :
          recordPrice E err (sampleRecord p (k+1) h b) = (if err then 0 else 1)+f (b 0 q,fun j => b j.succ) := by
        cases err <;> simp [sampleRecord,act,recordPrice,f,add_comm]
      simp_rw [expression]
      rw [lintegral_add_left measurable_const _,lintegral_const,measure_univ,mul_one,fresh,sum,deterministicCharge,act]

/-- Reading the supplied integer table by the actual measurable query
program gives the same return time and report, on every private plan. -/
theorem program_on_blocks (k : ℕ) (p : GamePlan n m) (b : Fin k→BinRow n m) :
    lastRecord (planProgram k) k p (fun i => some (b i.1 i.2)) =
      ((sampleRecord p k [] b).1,(sampleRecord p k [] b).2.map asAnswer) := by
  rw [planProgram_record]
  simpa using play_from_table p (extend k fun i => some (b i.1 i.2)) k [] b
    (fun i a => by simp [extend,i.isLt])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
