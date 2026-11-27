import MatrixGames.EquilibriumCertificates.RenewalRule
import MatrixGames.EquilibriumCertificates.TranscriptLikelihood

/-! # Independent observations in unequal deterministic periods

A finite collection of disjoint intervals can be padded and embedded into
equal-width independent tape blocks. This couples adaptive terminal records
with their exact product law, even when the policy and duration change. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.VaryingEpisodes
open MeasureTheory ProbabilityTheory Set Finset Function Renewal
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ} {A : Fin n→Fin m→ℝ} {c : ℝ≥0}

def start (H : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | j+1 => start H j+H j

theorem start_mono (H : ℕ→ℕ) : Monotone (start H) := monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem start_strict {H : ℕ→ℕ} (hp : ∀ j,0<H j) : StrictMono (start H) :=
  strictMono_nat_of_lt_succ (fun j => Nat.lt_add_of_pos_right (hp j))

def localTape (H : ℕ→ℕ) (j : ℕ) (ω : Tape n m) : Tape n m
  | none => seeds (ω none) j
  | some (t,a) => ω (some (start H j+t,a))

theorem localTape_m (H : ℕ→ℕ) (j : ℕ) : Measurable (localTape (n:=n) (m:=m) H j) := by
  apply measurable_pi_lambda; intro i
  cases i with
  | none => exact (seeds_m.eval (a:=j)).comp (measurable_pi_apply _)
  | some p => exact measurable_pi_apply _

theorem stage_agrees (P : Rule n m) (x y : Tape n m) (t : ℕ) (s : x none=y none)
    (eq : ∀ u<t,∀ a,x (some (u,a))=y (some (u,a))) : atStage P x t=atStage P y t := by
  have h (j) (lt : j≤t) : history P x j=history P y j := by
    induction j with
    | zero => rfl
    | succ i ih =>
      unfold history
      rw [s,ih (by omega)]; dsimp only; rw [eq i (by omega)]
  exact Prod.ext s (h t le_rfl)

private def remap (f : ℕ→ℕ) : Index n m → Index n m
  | none => none
  | some (t,a) => some (f t,a)

private theorem remap_inj {f : ℕ→ℕ} (h : Injective f) : Injective (remap (n:=n) (m:=m) f) := by
  rintro (_|⟨t,a⟩) (_|⟨u,b⟩) e
  · rfl
  · contradiction
  · contradiction
  · have p := Option.some.inj e
    have tt : t=u := h (congrArg Prod.fst p)
    have aa : a=b := congrArg Prod.snd p
    subst u; subst b; rfl

private def reorder (f : ℕ→ℕ) (ω : Tape n m) : Tape n m := ω ∘ remap f

private theorem reorder_law (E : CellLaws A c) {f : ℕ→ℕ} (hf : Injective f) :
    MeasurePreserving (reorder (n:=n) (m:=m) f) (law E) (law E) := by
  classical
  have mm : Measurable (reorder (n:=n) (m:=m) f) := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  refine ⟨mm,Measure.eq_infinitePi _ ?_⟩
  intro S s ms
  rw [Measure.map_apply mm (MeasurableSet.pi S.countable_toSet ms)]
  let g := remap (n:=n) (m:=m) f
  have ind := (independent_coordinates E).precomp (remap_inj hf)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at ind
  let b (i : Index n m) := if i∈S then s i else univ
  have mb i : MeasurableSet (b i) := by by_cases h : i∈S <;> simp [b,h,ms]
  have same : reorder f ⁻¹' pi (↑S) s = ⋂ i ∈ S,(fun ω : Tape n m => ω (g i)) ⁻¹' b i := by
    ext ω; simp [reorder,g,Set.mem_pi,b]
  rw [same,ind S (sets:=b) (fun i _ => mb i)]
  apply prod_congr rfl; intro i hi
  rw [show b i=s i from if_pos hi,←Measure.map_apply (measurable_pi_apply (g i)) (ms i hi),marginal_map]
  cases i <;> rfl

/-- Embed an arbitrarily prescribed finite renaming in an injective
time change on the full potential-observation tape. -/
private theorem extend_time {Z : Type*} [Fintype Z] (d e : Z→ℕ) (hd : Injective d) (he : Injective e) :
    ∃ f : ℕ→ℕ,Injective f ∧ ∀ z,f (d z)=e z := by
  classical
  let M := ∑ z,e z
  have le (z) : e z≤M := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ z)
  let f := fun t => if h : ∃ z,d z=t then e h.choose else M+1+t
  have yes z : f (d z)=e z := by
    have h : ∃ w,d w=d z := ⟨z,rfl⟩
    simp only [f,dif_pos h,hd h.choose_spec]
  refine ⟨f,?_,yes⟩
  intro t u h
  by_cases a : ∃ z,d z=t <;> by_cases b : ∃ z,d z=u
  · obtain ⟨z,rfl⟩ := a; obtain ⟨w,rfl⟩ := b
    exact congrArg d (he (by simpa only [yes] using h))
  · obtain ⟨z,rfl⟩ := a
    rw [yes,show f u=M+1+u from dif_neg b] at h
    have := le z; omega
  · obtain ⟨z,rfl⟩ := b
    rw [yes,show f t=M+1+t from dif_neg a] at h
    have := le z; omega
  · simpa only [f,dif_neg a,dif_neg b,Nat.add_left_cancel_iff] using h

theorem record_box (E : CellLaws A c) (H : ℕ→ℕ) (P : ℕ→Rule n m) (R : ℕ)
    (s : Fin R→Set Past) (ms : ∀ j,MeasurableSet (s j)) :
    law E {ω | ∀ j : Fin R,atStage (P j) (localTape H j ω) (H j)∈s j} =
      ∏ j : Fin R,law E ((fun ω => atStage (P j) ω (H j)) ⁻¹' s j) := by
  classical
  let M := (∑ i : Fin R,H i)+1
  have hp : 0<M := Nat.succ_pos _
  have hl (i : Fin R) : H i≤M := by
    have := single_le_sum (f:=fun j : Fin R => H j.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact this.trans (Nat.le_succ _)
  let Z := Σ j : Fin R,Fin (H j)
  let d := fun z : Z => z.1.val*M+z.2.val
  let e := fun z : Z => start H z.1.val+z.2.val
  have di : Injective d := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change i.val*M+u.val=j.val*M+v.val at h
    have a := u.isLt.trans_le (hl i)
    have b := v.isLt.trans_le (hl j)
    have jj : i=j := by
      apply Fin.ext
      have cancel (r v : ℕ) (hv : v<M) : (r*M+v)/M=r := by
        simpa only [Nat.add_comm (r*M) v,Nat.div_eq_of_lt hv,Nat.zero_add] using Nat.add_mul_div_right v r hp
      simpa only [cancel _ _ a,cancel _ _ b] using congrArg (fun t => t/M) h
    subst j
    obtain rfl := Fin.ext (Nat.add_left_cancel h); rfl
  have ei : Injective e := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change start H i+u.val=start H j+v.val at h
    have bound {i j : Fin R} (k : Fin (H i)) (lt : i<j) : start H i+k.val<start H j := by
      exact (Nat.add_lt_add_left k.isLt _).trans_le (start_mono H (show i.val+1≤j.val from lt))
    have jj : i=j := by
      rcases lt_trichotomy i j with l|l|l
      · have := bound u l; omega
      · exact l
      · have := bound v l; omega
    subst j
    obtain rfl := Fin.ext (Nat.add_left_cancel h); rfl
  obtain ⟨f,hf,ff⟩ := extend_time d e di ei
  let b := fun (j : Fin R) (x : Samples n m M) => atStage (P j) (blockTape x) (H j)
  have bm (j : Fin R) : Measurable (b j) := (measurable_atStage _ _).comp blockTape_m
  let F := fun ω : Tape n m => fun j : Fin R => input M j (reorder f ω)
  have joint : MeasurePreserving F (law E) (Measure.pi fun _ : Fin R => blockLaw E M) := (joint_inputs E M R).comp (reorder_law E hf)
  have rec (j : Fin R) (ω : Tape n m) : b j (F ω j) = atStage (P j) (localTape H j ω) (H j) := by
    apply stage_agrees (P j) (blockTape (F ω j)) (localTape H j ω) (H j) (by rfl)
    intro k hk a
    change (if h : k<M then _ else 0)=_
    rw [dif_pos (hk.trans_le (hl j))]
    change ω (some (f (j.val*M+k),a))=ω (some (start H j+k,a))
    exact congrArg (fun t => ω (some (t,a))) (ff ⟨j,⟨k,hk⟩⟩)
  have ev : {ω | ∀ j : Fin R,atStage (P j) (localTape H j ω) (H j)∈s j} = F ⁻¹' univ.pi (fun j => b j ⁻¹' s j) := by
    ext ω; simp only [mem_setOf_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,rec]
  rw [ev,←Measure.map_apply joint.measurable (MeasurableSet.univ_pi (fun j => bm j (ms j))),joint.map_eq,Measure.pi_pi]
  apply prod_congr rfl; intro j _
  let q := fun y : Past => pastPrefix (H j) y
  have stage (x : Tape n m) : q (atStage (P j) x M)=atStage (P j) x (H j) := stage_prefix _ _ (hl j)
  have m := stage_law (P j) E M
  let D := q ⁻¹' s j
  have md : MeasurableSet D := measurable_pastPrefix _ (ms j)
  change blockLaw E M (b j ⁻¹' s j) = _
  have eq : b j ⁻¹' s j=(fun z => atStage (P j) (blockTape (H:=M) z) M) ⁻¹' D := by
    ext z; change b j z∈s j ↔ q (atStage (P j) (blockTape z) M)∈s j; rw [stage]
  rw [eq,←Measure.map_apply m.measurable md,m.map_eq,Measure.map_apply (measurable_atStage _ _) md]
  congr 1; ext z; change q (atStage (P j) z M)∈s j ↔ atStage (P j) z (H j)∈s j; rw [stage]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.VaryingEpisodes
