import MatrixGames.EquilibriumCertificates.FallbackPolicyEncoding

/-! Exact pathwise payoffs of the finite program, including horizon reports and overflow. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory Function FiniteExperiment
noncomputable section
variable {n m : ℕ} {Y O R Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R]
abbrev Row (n m : ℕ) (Y : Type*) := Cell n m→Option Y

def accepted : Unit⊕O→Option O
  | .inl _ => none
  | .inr x => some x

def sampleRecord (p : Tables n m Y O) : (k : ℕ)→History n m Y→(Fin k→Row n m Y)→ℕ×Option O
  | 0,h,_ => (0,(p h).elim accepted (fun _ => none))
  | k+1,h,b => match p h with
    | .inl x => (0,accepted x)
    | .inr q => match b 0 q with
      | none => (1,none)
      | some y => let v := sampleRecord p k (h++[(q,y)]) (fun j => b j.succ)
                  (v.1+1,v.2)

private def finish (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (b : Input n m Y) :
    ℕ→ℕ→State n m Y R→State n m Y R
  | 0,_,s => s
  | k+1,t,s => finish P H z b k (t+1) (next P H t z (b t) s)

private theorem finish_run (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (b : Input n m Y) (k t : ℕ) :
    finish P H z b k t (run P H z b t)=run P H z b (t+k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [finish,←run,ih]; congr 1; omega

private theorem finish_done (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (b : Input n m Y)
    (k t : ℕ) (v : ℕ×Option R) : finish P H z b k t (.inl v)=.inl v := by
  induction k generalizing t with | zero => rfl | succ k ih => exact ih (t+1)

private theorem finish_record (P : Program n m Y Ω R) (z : Ω) (bins : Input n m Y) (H k : ℕ)
    (h : History n m Y) (endAt : h.length+k=H) (b : Fin k→Row n m Y)
    (seen : ∀ (j : Fin k) q,bins (h.length+j.val) q=b j q) :
    let r := sampleRecord (encodeProgram P id z) k h b
    finish P H z bins k h.length (inspect P H h.length z (asPath h))=.inl (h.length+r.1,r.2) := by
  induction k generalizing h with
  | zero =>
    simp only [Nat.add_zero] at endAt
    rw [finish,sampleRecord,inspect]
    dsimp only [encodeProgram]
    rcases a : P.choose h.length (z,asPath h) with (x|q)
    · cases x <;> simp [encodeAction,accepted]
    · simp [encodeAction,endAt]
  | succ k ih =>
    have before : h.length<H := by omega
    rw [finish,sampleRecord,inspect]
    dsimp only [encodeProgram]
    rcases a : P.choose h.length (z,asPath h) with (x|q)
    · cases x <;> simp [encodeAction,accepted,next,finish_done]
    · simp only [encodeAction,if_pos before,next]
      have now := seen 0 q
      simp only [Fin.val_zero,Nat.add_zero] at now
      rw [now]
      cases sym : b 0 q with
      | none => simp [finish_done]
      | some y =>
        dsimp only
        rw [asPath_snoc]
        have next := ih (h++[(q,y)]) (by simp;omega) (fun j => b j.succ) (by
          intro j s; simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using seen j.succ s)
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using next

theorem read_program (P : Program n m Y Ω R) (z : Ω) (H : ℕ) (b : Fin H→Row n m Y) :
    lastRecord P H z (fun i => b i.1 i.2)=sampleRecord (encodeProgram P id z) H [] b := by
  have link := finish_record P z (extend H fun i => b i.1 i.2) H H [] (by simp) b
    (fun j s => by simp [extend,j.isLt])
  change finish P H z (extend H fun i => b i.1 i.2) H 0 (run P H z (extend H fun i => b i.1 i.2) 0) = _ at link
  rw [finish_run,Nat.zero_add] at link
  simp [lastRecord,link]

theorem map_record (f : O→R) (p : Tables n m Y O) (k : ℕ) (h : History n m Y) (b : Fin k→Row n m Y) :
    sampleRecord (fun h => (p h).map (Sum.map id f) id) k h b =
      ((sampleRecord p k h b).1,(sampleRecord p k h b).2.map f) := by
  induction k generalizing h with
  | zero => rcases eq : p h with ((u|x)|q) <;> simp [sampleRecord,eq,accepted]
  | succ k ih =>
    rw [sampleRecord,sampleRecord]
    rcases p h with ((u|x)|q) <;> simp only [Sum.map_inl,Sum.map_inr,id_eq]
    · rfl
    · rfl
    · cases b 0 q with
      | none => rfl
      | some y => dsimp only; rw [ih]

theorem read_plan [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSpace O] (f : O→R) (mf : Measurable f)
    (p : Tables n m Y O) (H : ℕ) (b : Fin H→Row n m Y) :
    lastRecord (decodeProgram f mf) H p (fun i => b i.1 i.2) =
      ((sampleRecord p H [] b).1,(sampleRecord p H [] b).2.map f) := by
  rw [read_program,encode_decode,map_record]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
