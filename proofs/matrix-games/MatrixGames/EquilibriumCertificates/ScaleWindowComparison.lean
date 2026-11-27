import MatrixGames.EquilibriumCertificates.SharpExpectedLower
import MatrixGames.EquilibriumCertificates.UnknownScaleAlternatives

/-! # Comparing stopping windows at different Gaussian row tilts -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ}

theorem bounded_record_drift (P : Rule n m) (A : Fin n → Fin m → ℝ) (u : Cell n m → ℝ)
    {v : ℝ} (hu : ∀ i, (u i)^2≤v) (t : ℕ) (h : Past) :
    recordDrift u (gaussianRecord P A id t h) ≤ t*v/2 := by
  let xs := gaussianRecord P A id t h
  have len (k : ℕ) (h : Past) : (gaussianRecord P A id k h).length = k := by
    induction k generalizing h with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _)
  have counts (l : List (Cell n m × ℝ)) : ∑ i, recordCount l i = l.length := by
    induction l with
    | nil => simp [recordCount]
    | cons hd l ih =>
      obtain ⟨j,b⟩ := hd
      have eq (i : Cell n m) : recordCount ((j,b)::l) i = recordCount l i + if i=j then 1 else 0 := by
        by_cases e : i=j
        · subst i; simp [recordCount]
        · simp [recordCount,e,Function.update_of_ne]
      simp only [eq,Finset.sum_add_distrib,ih]
      simp
  calc
    _ ≤ ∑ i, (recordCount xs i:ℝ)*v/2 := Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg _)) (by norm_num)
    _ = _ := by rw [←Finset.sum_div,←Finset.sum_mul,←Nat.cast_sum,counts,len]

/-- A deterministic cap allows comparison of every measurable past event,
including its selected first-stop window. -/
theorem stage_event_comparison (P : Rule n m) (A B : Fin n → Fin m → ℝ) (t : ℕ) (S : Set Past)
    (mS : MeasurableSet S) {d s a : ℝ} (ha : 0≤a)
    (hd : ∀ h,recordDrift (shiftOf A B) (gaussianRecord P A id t h)≤d) :
    (law (gaussianCells A)).real {ω | atStage P ω t∈S} ≤
      exp (d+s)*(law (gaussianCells B)).real {ω | atStage P ω t∈S} + exp (a^2*d-a*s) := by
  let u := shiftOf A B
  let v := fun i => -a*u i
  have alt : shiftedBoard A id u=B := by funext i j; simp [shiftedBoard,u,shiftOf]
  have l := capped_density_comparison P A u t S mS (d+s)
  rw [alt] at l
  have r := capped_density_comparison P A v t univ MeasurableSet.univ (a^2*d-a*s)
  simp only [mem_univ,setOf_true,measure_univ,mul_one,true_and] at r
  have H := (measure_mono (μ:=law (gaussianCells A)) (s:={ω | atStage P ω t∈S})
    (t := {ω | atStage P ω t∈S ∧ exp (-(d+s))≤cappedDensity P A u t (atStage P ω t)} ∪
      {ω | exp (-(a^2*d-a*s))≤cappedDensity P A v t (atStage P ω t)}) (by
        intro ω hs
        rcases tilt_dichotomy u _ ha (s:=s) (hd (atStage P ω t)) with left|right
        · exact Or.inl ⟨hs,left⟩
        · apply Or.inr; rw [show -(a^2*d-a*s)=a*s-a^2*d by ring]; exact right)).trans
      ((measure_union_le _ _).trans (add_le_add l r))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _),ENNReal.ofReal_ne_top⟩) H
  simpa only [measureReal_def,ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] using hreal

private theorem four_exp : exp (-4)≤1/16 := by
  have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 4
  rw [←Real.exp_nat_mul] at h4
  rw [Real.exp_neg]
  rw [←one_div]
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16)
  norm_num at h4
  exact h4

private theorem tilt_drift_bound (P : Rule 2 2) (a b : ℝ) (t : ℕ) (h : Past) :
    recordDrift (shiftOf (rowTiltBoard a) (rowTiltBoard b)) (gaussianRecord P (rowTiltBoard a) id t h) ≤ t*(b-a)^2/2 := by
  apply bounded_record_drift
  rintro ⟨i,j⟩
  by_cases e : i=0
  · simp [shiftOf,rowTiltBoard,additivePayoff,tiltRow,e]
  · simp [shiftOf,rowTiltBoard,additivePayoff,tiltRow,e,sq_nonneg]

/-- At a short cap a correct procedure rarely returns: every possible output
is invalid at one of the two signs of an admissible tilt. -/
theorem tilt_early_small {ε δ θ : ℝ} (he : 0<ε) (ht : 4*ε≤θ) (hd : 0<δ) (small : δ≤1/10)
    {P : Rule 2 2} (correct : globallyCorrect P 1 ε δ) (t : ℕ) (time : t*θ^2≤1/200) :
    (law (gaussianCells (rowTiltBoard θ))).real (earlyReturn P t) ≤ 1/2 := by
  let A := rowTiltBoard θ
  let B := rowTiltBoard (-θ)
  let z := cappedReport P (0,0) t
  let S : Set Past := {h | seenStop P (t+1) h ∧ ¬Good B ε (z h).1 (z h).2}
  have mz := measurable_cappedReport P (0,0) t
  have mS : MeasurableSet S := (seenStop_measurable P _).inter
    (measurable_good B ε (measurable_fst.comp mz) (measurable_snd.comp mz)).compl
  have sub : {ω | atStage P ω t∈S} ⊆ error P B ε := by
    rintro ω ⟨seen,bad⟩
    obtain ⟨k,hk,fs⟩ := (cappedReturn_iff P ω t).mp seen
    exact ⟨k,fs,fun good => bad (by dsimp only [z]; rw [cappedReport_firstStop P (0,0) ω fs hk]; exact good)⟩
  have err (G : Fin 2 → Fin 2 → ℝ) : (law (gaussianCells G)).real (error P G ε)≤δ := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal hd.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (correct G (gaussianCells G)).2
  have hb := (measureReal_mono (μ:=law (gaussianCells B)) sub).trans (err B)
  have compare := stage_event_comparison P A B t S mS (d:=1/100) (s:=1/2) (a:=10) (by norm_num)
    (fun h => (tilt_drift_bound P θ (-θ) t h).trans (by nlinarith only [time]))
  have split : earlyReturn P t ⊆ error P A ε ∪ {ω | atStage P ω t∈S} := by
    rintro ω ⟨k,hk,fs⟩
    by_cases good : Good A ε (P.advice k (atStage P ω k)).1 (P.advice k (atStage P ω k)).2
    · apply Or.inr
      refine ⟨(cappedReturn_iff P ω t).mpr ⟨k,hk,fs⟩,?_⟩
      dsimp only [z]; rw [cappedReport_firstStop P (0,0) ω fs hk]
      exact fun neg => scale_answers_disjoint he ht _ _ ⟨good,neg⟩
    · exact Or.inl ⟨k,fs,good⟩
  have hsplit := (measureReal_mono (μ:=law (gaussianCells A)) split).trans (measureReal_union_le _ _)
  have es : exp (1/100+1/2) ≤ 3 := (exp_le_exp.mpr (by norm_num : (1:ℝ)/100+1/2≤1)).trans
    (exp_one_lt_d9.le.trans (by norm_num))
  norm_num only [show (10:ℝ)^2*(1/100)-10*(1/2)=-4 by norm_num] at compare
  have all := (mul_le_mul es hb measureReal_nonneg (by norm_num)).trans (mul_le_mul_of_nonneg_left small (by norm_num))
  linarith only [hsplit,err A,compare,all,four_exp,small]

/-- The event depends only on the stopping time, so every scale is compared
on a common probability space without matching the returned answers. -/
def timeWindow (P : Rule n m) (l t : ℕ) := {ω | ω ∈ earlyReturn P t ∧ ω ∉ earlyReturn P l}

theorem timeWindow_observable (P : Rule n m) {l t : ℕ} (le : l≤t) :
    ∃ S : Set Past, MeasurableSet S ∧ timeWindow P l t = {ω | atStage P ω t∈S} := by
  let S := {h | seenStop P (t+1) h ∧ ¬seenStop P (l+1) (pastPrefix l h)}
  refine ⟨S,(seenStop_measurable P _).inter (((measurable_pastPrefix l) (seenStop_measurable P _)).compl),?_⟩
  ext ω
  change (ω∈earlyReturn P t ∧ ω∉earlyReturn P l) ↔
    (seenStop P (t+1) (atStage P ω t) ∧ ¬seenStop P (l+1) (pastPrefix l (atStage P ω t)))
  rw [stage_prefix _ _ le,cappedReturn_iff,cappedReturn_iff]; rfl

theorem timeWindow_measurable (P : Rule n m) {l t : ℕ} (le : l≤t) : MeasurableSet (timeWindow P l t) := by
  obtain ⟨S,mS,eq⟩ := timeWindow_observable P le
  rw [eq]; exact (measurable_atStage P t) mS

theorem timeWindow_disjoint (P : Rule n m) {l t l' t' : ℕ} (gap : t≤l') :
    Disjoint (timeWindow P l t) (timeWindow P l' t') := Set.disjoint_left.mpr (by
  rintro ω ⟨⟨k,hk,fs⟩,_⟩ ⟨_,late⟩
  exact late ⟨k,hk.trans gap,fs⟩)

/-- A window with a short initial cap and a sufficiently long terminal cap
has exponentially large reference mass at the zero row tilt. -/
theorem tilt_window_reference {ε δ θ : ℝ} (he : 0<ε) (ht : 4*ε≤θ) (hd : 0<δ) (small : δ≤1/10)
    {P : Rule 2 2} (correct : globallyCorrect P 1 ε δ) {l t : ℕ} (le : l≤t)
    (short : l*θ^2≤1/200) (cost : expected P (gaussianCells (rowTiltBoard θ)) < ENNReal.ofReal ((t:ℝ)/10)) :
    exp (-(3*((t:ℝ)*θ^2/2)+4))/4 ≤ (law (gaussianCells (rowTiltBoard 0))).real (timeWindow P l t) := by
  let A := rowTiltBoard θ
  let O := rowTiltBoard 0
  let μ := law (gaussianCells A)
  have e := tilt_early_small he ht hd small correct l short
  have late : 9/10 < μ.real (earlyReturn P t) := by
    by_contra! b
    have prob : μ (earlyReturn P t) ≤ ENNReal.ofReal (9/10) := by
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal b
    have h := early_expected P (gaussianCells A) t (d:=9/10) (by norm_num) prob
    have eq : (t:ℝ)*(1-9/10) = t/10 := by ring
    rw [eq] at h
    exact (not_lt_of_ge h) cost
  have w : 2/5 < μ.real (timeWindow P l t) := by
    have subs : earlyReturn P t ⊆ timeWindow P l t ∪ earlyReturn P l := by
      intro ω h; by_cases el : ω∈earlyReturn P l
      · exact Or.inr el
      · exact Or.inl ⟨h,el⟩
    have err := (measureReal_mono (μ:=μ) subs).trans (measureReal_union_le _ _)
    change μ.real (earlyReturn P l)≤1/2 at e
    linarith
  obtain ⟨S,mS,eqS⟩ := timeWindow_observable P le
  let d := (t:ℝ)*θ^2/2
  have dn : 0≤d := by dsimp [d]; positivity
  have compare := stage_event_comparison P A O t S mS (d:=d) (s:=2*d+4) (a:=1) (by norm_num)
    (fun h => (tilt_drift_bound P θ 0 t h).trans_eq (by dsimp [d]; ring))
  rw [←eqS] at compare
  have right : exp ((1:ℝ)^2*d-1*(2*d+4)) ≤ 1/16 :=
    (exp_le_exp.mpr (by linarith : (1:ℝ)^2*d-1*(2*d+4)≤ -4)).trans four_exp
  have lo : 1/4 ≤ exp (3*d+4)*(law (gaussianCells O)).real (timeWindow P l t) := by
    rw [show 3*d+4=d+(2*d+4) by ring]
    change 2/5 < (law (gaussianCells A)).real (timeWindow P l t) at w
    exact (show (1:ℝ)/4 ≤ 2/5-1/16 by norm_num).trans ((sub_le_iff_le_add).mpr
      ((w.le.trans compare).trans (add_le_add_left right _)))
  change exp (-(3*d+4))/4 ≤ _
  rw [Real.exp_neg]
  have b := (div_le_iff₀ (exp_pos (3*d+4))).mpr (by linarith only [lo] :
    1/4 ≤ (law (gaussianCells O)).real (timeWindow P l t)*exp (3*d+4))
  convert b using 1; ring


end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

