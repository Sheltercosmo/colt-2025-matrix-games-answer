import MatrixGames.EquilibriumCertificates.CyclicPayoffSampling

/-! # Dyadic sampling for a matrix game of two actions per player

A single cyclic schedule supplies estimates at every power of two. The rule
stops at the first epoch whose empirical confidence cube has a common answer.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Dyadic
open MeasureTheory ProbabilityTheory Real Set CommonAnswer Cyclic
open scoped ENNReal NNReal BigOperators
noncomputable section

def time (j : ℕ) := 4*2^j
def epoch (t : ℕ) := Nat.log 2 (t/4)
def width (c : ℝ≥0) (L : ℝ) (j : ℕ) := sqrt (2*c*L/(2:ℝ)^j)
def empirical (j : ℕ) := estimate (n:=2) (m:=2) (2^j)

@[simp] theorem epoch_time (j : ℕ) : epoch (time j) = j := by
  simp [epoch,time,Nat.log_pow]

theorem time_mono : StrictMono time := fun _ _ h => Nat.mul_lt_mul_of_pos_left
  (Nat.pow_lt_pow_right (by decide) h) (by decide)

def rule (ε : ℝ) (c : ℝ≥0) (L : ℝ) : Rule 2 2 where
  cell t _ := visits t
  cell_m _ := measurable_const
  halt t x := by classical exact if t=time (epoch t) then
      (if empirical (epoch t) x ∈ passSet ε (width c L (epoch t)) then true else false) else false
  halt_m t := by
    classical
    split_ifs
    · exact Measurable.ite ((pass_measurable ε _).preimage (estimate_measurable _)) measurable_const measurable_const
    · exact measurable_const
  advice t x := candidate ε (width c L (epoch t)) (code (width c L (epoch t)) (empirical (epoch t) x))
  advice_m t := (candidate_measurable _ _).comp (estimate_measurable _)

theorem stop_iff (ε : ℝ) (c : ℝ≥0) (L : ℝ) (t : ℕ) (ω : Tape 2 2) :
    stops (rule ε c L) t ω ↔ t=time (epoch t) ∧
      empirical (epoch t) (atStage (rule ε c L) ω t) ∈ passSet ε (width c L (epoch t)) := by
  classical
  change (if t=time (epoch t) then (if _ then true else false) else false) = true ↔ _
  split_ifs with h q
  · exact ⟨fun _ => ⟨h,q⟩,fun _ => rfl⟩
  · constructor
    · intro e; cases e
    · intro e; exact (q e.2).elim
  · constructor
    · intro e; cases e
    · intro e; exact (h e.1).elim

theorem stop_at (ε : ℝ) (c : ℝ≥0) (L : ℝ) (j : ℕ) (ω : Tape 2 2) :
    stops (rule ε c L) (time j) ω ↔
      empirical j (atStage (rule ε c L) ω (time j)) ∈ passSet ε (width c L j) := by
  simp [stop_iff]

theorem width_pos {c : ℝ≥0} {L : ℝ} (hc : 0<c) (hL : 0<L) (j : ℕ) : 0<width c L j := by
  unfold width
  positivity

theorem width_sq {c : ℝ≥0} {L : ℝ} (hL : 0≤L) (j : ℕ) :
    width c L j ^ 2 = 2*c*L/(2:ℝ)^j := by
  unfold width
  rw [Real.sq_sqrt (by positivity)]

theorem terminal {ε L : ℝ} {c : ℝ≥0} (he : 0<ε) (hc : 0<c) (hL : 0<L)
    {J : ℕ} (enough : 128*((c:ℝ)/ε^2)*L ≤ (2:ℝ)^J) (ω : Tape 2 2) :
    stops (rule ε c L) (time J) ω := by
  apply (stop_at ..).2
  let B := empirical J (atStage (rule ε c L) ω (time J))
  have close : cube B 0 B := by intro i j; simp
  apply pass_of_radius B B he (width_pos hc hL _) close
  apply le_trans _ (saddle_le_radius B he)
  have kpos : 0 < (2:ℝ)^J := by positivity
  have enough' : 128*c*L ≤ (2:ℝ)^J*ε^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos he)).mp
    convert enough using 1; ring
  have small : width c L J ^ 2 ≤ ε^2/64 := by
    rw [width_sq hL.le]
    apply (div_le_iff₀ kpos).mpr; nlinarith
  nlinarith [sq_nonneg (width c L J - ε/6),width_pos hc hL J,
    mul_pos he (width_pos hc hL J)]

def bad (P : Rule 2 2) (A : Fin 2→Fin 2→ℝ) (j : ℕ) (u : ℝ) :=
  {ω : Tape 2 2 | ¬cube A u (empirical j (atStage P ω (time j)))}

theorem bad_tail (ε : ℝ) {c : ℝ≥0} (hc : 0<c) (L : ℝ)
    {A : Fin 2→Fin 2→ℝ} (E : CellLaws A c) (j : ℕ) {u : ℝ} (hu : 0≤u) :
    (law E).real (bad (rule ε c L) A j u) ≤ 8*exp (-((2:ℝ)^j)*u^2/(2*c)) := by
  have h := cube_error (rule ε c L) (fun _ _ => rfl) E hc
    (k:=2^j) (pow_pos (by decide) _) hu
  convert h using 1
  push_cast
  ring

theorem correct {ε L δ : ℝ} {c : ℝ≥0} (he : 0<ε) (hc : 0<c) (hL : 0<L)
    {J : ℕ} (enough : 128*((c:ℝ)/ε^2)*L ≤ (2:ℝ)^J)
    (budget : (J+1:ℝ)*(8*exp (-L)) ≤ δ) : globallyCorrect (rule ε c L) c ε δ := by
  intro A E
  let P := rule ε c L
  have last := terminal he hc hL enough
  refine ⟨ae_of_all _ fun ω => ⟨time J,last ω⟩,?_⟩
  have sub : error P A ε ⊆ ⋃ j : Fin (J+1), bad P A j (width c L j) := by
    rintro ω ⟨t,first,no⟩
    have flag := (stop_iff ε c L t ω).mp first.1
    have hle : t≤time J := by by_contra! h; exact first.2 ⟨_,h⟩ (last ω)
    have ej : epoch t ≤ J := time_mono.le_iff_le.mp (flag.1 ▸ hle)
    apply mem_iUnion.mpr
    refine ⟨⟨epoch t,by omega⟩,?_⟩
    change ¬cube A _ (empirical (epoch t) (atStage P ω (time (epoch t))))
    rw [←flag.1]
    intro h
    apply no
    apply passed_cube_good A _ (width_pos hc hL _) flag.2
    intro i j
    simpa only [abs_sub_comm] using h i j
  have hreal := (measureReal_mono (μ:=law E) sub).trans (measureReal_iUnion_fintype_le _)
  have each j : (law E).real (bad P A j (width c L j)) ≤ 8*exp (-L) := by
    apply (bad_tail ε hc L E j (width_pos hc hL j).le).trans_eq
    rw [width_sq hL.le]
    congr 2
    have pc : (c:ℝ)≠0 := by exact_mod_cast hc.ne'
    field_simp; ring
  have out : (law E).real (error P A ε) ≤ δ := hreal.trans ((Finset.sum_le_sum
    (fun (j:Fin (J+1)) _ => each j)).trans (by simpa using budget))
  rw [←ENNReal.ofReal_toReal (measure_ne_top (law E) _)]
  exact ENNReal.ofReal_le_ofReal out

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Dyadic

