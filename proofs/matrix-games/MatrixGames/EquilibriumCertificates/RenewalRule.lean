import MatrixGames.EquilibriumCertificates.IndependentEpisodes
import MatrixGames.EquilibriumCertificates.GatedSampling

/-! # Repeated independent validation periods

A period can query cells adaptively. Each subsequent period receives a fresh
private seed and sees only observations from that period. The first accepted
report is returned. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RenewalRule
open MeasureTheory ProbabilityTheory Set Finset Function Renewal
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} {A : Fin n→Fin m→ℝ} {c : ℝ≥0}

def view (H j l : ℕ) (h : Past) : Past :=
  (seeds h.1 j,fun u => if u<l then h.2 (j*H+u) else 0)

theorem view_m (H j l : ℕ) : Measurable (view H j l) := by
  apply Measurable.prodMk ((seeds_m.eval (a:=j)).comp measurable_fst)
  apply measurable_pi_lambda; intro u
  by_cases h : u<l
  · simpa [h] using (measurable_snd.eval (a:=j*H+u) : Measurable fun h : Past => h.2 (j*H+u))
  · simp only [if_neg h]; exact measurable_const

def restart (P : Rule n m) (H : ℕ) (U : Set Past) (mU : MeasurableSet U)
    (r : Past→Answer n m) (mr : Measurable r) : Rule n m where
  cell t h := P.cell (t%H) (view H (t/H) (t%H) h)
  halt t h := by
    classical exact if t=(t/H-1+1)*H ∧ 0<t then decide (view H (t/H-1) H h ∈ U) else false
  advice t h := r (view H (t/H-1) H h)
  cell_m _ := (P.cell_m _).comp (view_m _ _ _)
  halt_m t := by
    classical
    by_cases e : t=(t/H-1+1)*H ∧ 0<t
    · simp only [if_pos e]; exact (measurable_of_countable (fun p : Prop => decide p)).comp (measurableSet_setOf.mp ((view_m _ _ _) mU))
    · simp only [if_neg e]; exact measurable_const
  advice_m _ := mr.comp (view_m _ _ _)

private theorem history_unfilled (P : Rule n m) (ω : Tape n m) {l u : ℕ} (hu : l≤u) :
    history P ω l u=0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [history,Function.update_of_ne (by omega)]
    exact ih (by omega)

section
variable (P : Rule n m) (H : ℕ) (U : Set Past) (mU : MeasurableSet U)
  (r : Past→Answer n m) (mr : Measurable r)
local notation "Q" => restart P H U mU r mr

theorem local_stage (hp : 0<H) (ω τ : Tape n m) (j : ℕ)
    (sseed : τ none=seeds (ω none) j)
    (sread : ∀ l, l<H → ∀ a, τ (some (l,a))=ω (some (j*H+l,a))) {l : ℕ} (hl : l≤H) :
    view H j l (atStage Q ω (j*H+l)) = atStage P τ l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    apply Prod.ext
    · exact sseed.symm
    funext u
    change (if u<l then history Q ω (j*H+l) (j*H+u) else 0)=history P τ l u
    by_cases ul : u<l
    · have uh : u<H := ul.trans_le hl
      rw [if_pos ul,history_recorded Q ω (Nat.add_lt_add_left ul _),history_recorded P τ ul,sread u uh]
      apply congrArg ω; congr 2
      change P.cell ((j*H+u)%H) (view H ((j*H+u)/H) ((j*H+u)%H) _) = _
      rw [Nat.mul_add_mod_of_lt uh,show (j*H+u)/H=j from by simpa [Nat.div_eq_of_lt uh,Nat.add_comm] using Nat.add_mul_div_right u j hp,ih u ul uh.le]
    · rw [if_neg ul,history_unfilled P τ (by omega)]

theorem stop_spec (hp : 0<H) (ω : Tape n m) (t : ℕ) :
    stops Q t ω ↔ ∃ j, t=(j+1)*H ∧ view H j H (atStage Q ω t)∈U := by
  classical
  change (if _ then decide _ else false) = true ↔ _
  by_cases e : t=(t/H-1+1)*H ∧ 0<t
  · simp only [if_pos e,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨_,e.1,h⟩
    · rintro ⟨j,eq,h⟩
      have jj : t/H-1=j := by rw [eq,Nat.mul_div_cancel _ hp]; omega
      rw [jj]; exact h
  · rw [if_neg e]; simp only [Bool.false_eq_true,false_iff]
    rintro ⟨j,eq,h⟩
    apply e; subst t
    rw [Nat.mul_div_cancel _ hp,Nat.add_sub_cancel]
    exact ⟨rfl, Nat.mul_pos (by omega) hp⟩

theorem end_report (hp : 0<H) (ω : Tape n m) (j : ℕ) :
    (Q).advice ((j+1)*H) (atStage Q ω ((j+1)*H)) =
      r (view H j H (atStage Q ω ((j+1)*H))) := by
  change r (view H ((j+1)*H/H-1) _ _) = _
  rw [Nat.mul_div_cancel _ hp,Nat.add_sub_cancel]

variable {H}

/-- The observed terminal record in the jth finite period. -/
def record (j : ℕ) (ω : Tape n m) : Past := atStage P (blockTape (input H j ω)) H

theorem record_m (j : ℕ) : Measurable (record P (H:=H) j) :=
  (measurable_atStage P H).comp (blockTape_m.comp (input_m H j))

theorem record_eq (hp : 0<H) (j : ℕ) (ω : Tape n m) :
    view H j H (atStage Q ω ((j+1)*H)) = record P (H:=H) j ω := by
  rw [Nat.add_mul,Nat.one_mul]
  apply local_stage P H U mU r mr hp ω _ j rfl _ le_rfl
  intro l hl a
  simp [blockTape,input,hl]

theorem endpoint (hp : 0<H) (j : ℕ) (ω : Tape n m) :
    stops Q ((j+1)*H) ω ↔ record P (H:=H) j ω∈U := by
  rw [stop_spec P H U mU r mr hp]
  constructor
  · rintro ⟨l,e,hl⟩
    have jl : j=l := by have := Nat.eq_of_mul_eq_mul_right hp e; omega
    subst l
    rwa [record_eq P U mU r mr hp] at hl
  · intro h
    exact ⟨j,rfl,(record_eq P U mU r mr hp j ω) ▸ h⟩

theorem record_box (E : CellLaws A c) (N : ℕ) (s : Fin N→Set Past) (ms : ∀ i,MeasurableSet (s i)) :
    law E {ω | ∀ j : Fin N,record P (H:=H) j ω ∈ s j} =
      ∏ j,law E ((fun ω => atStage P ω H) ⁻¹' s j) := by
  let f := fun (z : Samples n m H) => atStage P (blockTape z) H
  have transport := stage_law P E H
  let B := fun i : Fin N => f ⁻¹' s i
  have mb (i) : MeasurableSet (B i) := transport.measurable (ms i)
  let F := fun ω : Tape n m => fun i : Fin N => input H i ω
  have joint := joint_inputs E H N
  have eq : {ω | ∀ j : Fin N,record P (H:=H) j ω ∈ s j}= F ⁻¹' univ.pi B := by
    ext; simp [record,F,B,f,Set.mem_pi]
  rw [eq,←Measure.map_apply joint.measurable (MeasurableSet.univ_pi mb),joint.map_eq,Measure.pi_pi]
  apply prod_congr rfl
  intro i _
  change blockLaw E H (f ⁻¹' s i) = _
  rw [←Measure.map_apply transport.measurable (ms i),transport.map_eq,Measure.map_apply (measurable_atStage P H) (ms i)]

def misses (j : ℕ) := {ω : Tape n m | ∀ i : Fin j,record P (H:=H) i ω∉U}

include mU in
theorem misses_m (j : ℕ) : MeasurableSet (misses P (H:=H) U j) := by
  simp only [misses,Set.setOf_forall]
  exact .iInter fun i => ((record_m P _) mU).compl

include mU in
theorem misses_prob (E : CellLaws A c) (j : ℕ)
    (accept : (2:ℝ≥0∞)⁻¹ ≤ law E ((fun ω => atStage P ω H) ⁻¹' U)) :
    law E (misses P (H:=H) U j) ≤ (2:ℝ≥0∞)⁻¹^j := by
  have one : law E ((fun ω => atStage P ω H) ⁻¹' Uᶜ) ≤ (2:ℝ≥0∞)⁻¹ := by
    rw [preimage_compl,measure_compl ((measurable_atStage P H) mU) (measure_ne_top _ _),measure_univ]
    simpa only [ENNReal.one_sub_inv_two] using tsub_le_tsub_left accept 1
  have h := record_box P (H:=H) E j (fun _ => Uᶜ) (fun _ => mU.compl)
  change law E (misses P (H:=H) U j) = _ at h
  rw [h]; simpa using pow_le_pow_left' one j

private theorem geometric_cost : (∑' j : ℕ, (2:ℝ≥0∞)⁻¹^j)=2 := by
  simp only [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]

theorem cost (hp : 0<H) (E : CellLaws A c)
    (accept : (2:ℝ≥0∞)⁻¹ ≤ law E ((fun ω => atStage P ω H) ⁻¹' U)) :
    expected Q E ≤ 2*(H:ℝ≥0∞) := by
  classical
  haveI : NeZero H := ⟨hp.ne'⟩
  let alive := fun (t : ℕ) (ω : Tape n m) => if ∀ j : Fin (t+1),¬stops Q j ω then (1:ℝ≥0∞) else 0
  have per (j : ℕ) (u : Fin H) (ω : Tape n m) : alive (j*H+u) ω ≤
      (misses P (H:=H) U j).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    by_cases a : ∀ i : Fin (j*H+u+1), ¬stops Q i ω
    · have good : ω∈misses P (H:=H) U j := by
        intro i hi
        have lt : (i.val+1)*H<j*H+u.val+1 := by
          have := Nat.mul_le_mul_right H (show i.val+1≤j from i.isLt); omega
        exact a ⟨_,lt⟩ ((endpoint P U mU r mr hp i ω).mpr hi)
      simp only [alive,if_pos a,Set.indicator_of_mem good,le_rfl]
    · simp [alive,a]
  have all (ω : Tape n m) : count Q ω ≤
      ∑' j : ℕ, (H:ℝ≥0∞)*(misses P (H:=H) U j).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    change (∑' t,alive t ω) ≤ _
    rw [←(Nat.divModEquiv H).symm.tsum_eq (fun t => alive t ω),ENNReal.tsum_prod']
    apply ENNReal.tsum_le_tsum; intro j
    rw [tsum_fintype]
    exact (sum_le_sum (fun u _ => per j u ω)).trans_eq (by simp [nsmul_eq_mul])
  refine (lintegral_mono (μ:=law E) all).trans ?_
  rw [lintegral_tsum (fun j => (measurable_const.mul (measurable_const.indicator (misses_m P U mU j))).aemeasurable)]
  calc
    _ ≤ ∑' j : ℕ, (H:ℝ≥0∞)*((2:ℝ≥0∞)⁻¹^j) := by
      apply ENNReal.tsum_le_tsum; intro j
      rw [lintegral_const_mul _ (measurable_const.indicator (misses_m P U mU j)),
        lintegral_indicator_const (misses_m P U mU j),one_mul]
      exact mul_le_mul_left' (misses_prob P U mU E j accept) _
    _ = _ := by rw [ENNReal.tsum_mul_left,geometric_cost,mul_comm]

theorem termination (hp : 0<H) (E : CellLaws A c)
    (accept : (2:ℝ≥0∞)⁻¹ ≤ law E ((fun ω => atStage P ω H) ⁻¹' U)) :
    ∀ᵐ ω ∂law E, ∃ t, stops Q t ω := by
  classical
  have fin := (cost P U mU r mr hp E accept).trans_lt (by finiteness : 2*(H:ℝ≥0∞)<⊤)
  filter_upwards [ae_lt_top (measurable_count Q) fin.ne] with ω hc
  by_contra! h
  have all (t : ℕ) : ∀ i : Fin (t+1),¬stops Q i ω := fun i => h i
  unfold count at hc
  have each (t : ℕ) : (if ∀ i : Fin (t+1),¬stops Q i ω then (1:ℝ≥0∞) else 0)=1 := if_pos (all t)
  simp_rw [each] at hc
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hc
  exact hc.false

include mU in
theorem last_bad_probability (E : CellLaws A c) (j : ℕ) {D : Set Past} (md : MeasurableSet D)
    (accept : (2:ℝ≥0∞)⁻¹ ≤ law E ((fun ω => atStage P ω H) ⁻¹' U)) :
    law E (misses P (H:=H) U j ∩ (record P (H:=H) j ⁻¹' D)) ≤
      (2:ℝ≥0∞)⁻¹^j * law E ((fun ω => atStage P ω H) ⁻¹' D) := by
  let s : Fin (j+1)→Set Past := Fin.lastCases D (fun _ => Uᶜ)
  have ms (i) : MeasurableSet (s i) := by
    induction i using Fin.lastCases with
    | last => simpa [s] using md
    | cast i => simpa [s] using mU.compl
  have equiv : misses P (H:=H) U j ∩ (record P (H:=H) j ⁻¹' D) =
      {ω | ∀ i : Fin (j+1), record P (H:=H) i ω∈s i} := by
    ext ω
    constructor
    · rintro ⟨hh,hd⟩ i
      induction i using Fin.lastCases with
      | last => simpa [s] using hd
      | cast i => simpa [s] using hh i
    · intro h
      exact ⟨fun i => by simpa [s] using h i.castSucc,by simpa [s] using h (Fin.last j)⟩
  rw [equiv,record_box P E _ s ms,Fin.prod_univ_castSucc]
  simp only [s,Fin.lastCases_castSucc,Fin.lastCases_last,prod_const,card_univ,Fintype.card_fin]
  have first := record_box P (H:=H) E j (fun _ => Uᶜ) (fun _ => mU.compl)
  change law E (misses P (H:=H) U j)=_ at first
  simp only [prod_const,card_univ,Fintype.card_fin] at first
  exact mul_le_mul_right' (first ▸ misses_prob P U mU E j accept) _

theorem correct {ε δ : ℝ} (hp : 0<H)
    (accept : ∀ (B : Fin n→Fin m→ℝ) (E : CellLaws B c),
      (2:ℝ≥0∞)⁻¹ ≤ law E ((fun ω => atStage P ω H) ⁻¹' U))
    (bad : ∀ (B : Fin n→Fin m→ℝ) (E : CellLaws B c),
      law E {ω | atStage P ω H ∈ U ∧ ¬Good B ε (r (atStage P ω H)).1 (r (atStage P ω H)).2}
        ≤ ENNReal.ofReal (δ/2)) :
    globallyCorrect Q c ε δ := by
  classical
  intro B E
  refine ⟨termination P U mU r mr hp E (accept B E),?_⟩
  let D := {h : Past | h∈U ∧ ¬Good B ε (r h).1 (r h).2}
  have md : MeasurableSet D := mU.inter (measurable_good B ε mr.fst mr.snd).compl
  have sub : error Q B ε ⊆ ⋃ j : ℕ, misses P (H:=H) U j ∩ (record P (H:=H) j ⁻¹' D) := by
    rintro ω ⟨t,⟨st,first⟩,wrong⟩
    obtain ⟨j,eq,_⟩ := (stop_spec P H U mU r mr hp ω t).mp st
    subst t
    have aw := (endpoint P U mU r mr hp j ω).mp st
    rw [end_report P H U mU r mr hp,record_eq P U mU r mr hp] at wrong
    refine mem_iUnion.mpr ⟨j,?_,aw,wrong⟩
    intro i hi
    have lt := Nat.mul_lt_mul_of_pos_right (show i.val+1<j+1 from Nat.succ_lt_succ i.isLt) hp
    exact first ⟨_,lt⟩ ((endpoint P U mU r mr hp i ω).mpr hi)
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  calc
    _ ≤ ∑' j : ℕ,(2:ℝ≥0∞)⁻¹^j * ENNReal.ofReal (δ/2) := ENNReal.tsum_le_tsum fun j =>
      (last_bad_probability P U mU E j md (accept B E)).trans (mul_le_mul_left' (bad B E) _)
    _ = _ := by
      rw [ENNReal.tsum_mul_right,geometric_cost,←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring

end
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RenewalRule
