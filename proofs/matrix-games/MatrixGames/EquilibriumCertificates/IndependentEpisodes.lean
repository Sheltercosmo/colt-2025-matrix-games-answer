import MatrixGames.EquilibriumCertificates.PrivateSeedSimulation
import MatrixGames.EquilibriumCertificates.GaussianBoardPosterior

/-! # Independent finite experiments from a single private seed and observation tape

The samples used in different periods occupy disjoint physical times. The
joint law includes all possible adaptive queries within each period.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Renewal
open MeasureTheory ProbabilityTheory Set Finset Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m H : ℕ} {A : Fin n→Fin m→ℝ} {c : ℝ≥0}

local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

def seeds : ℝ→ℕ→ℝ := Classical.choose private_uniform_simulates_iid
theorem seeds_m : Measurable seeds := (Classical.choose_spec private_uniform_simulates_iid).1
theorem seeds_law : seedLaw.map seeds=Measure.infinitePi (fun _ : ℕ => seedLaw) :=
  (Classical.choose_spec private_uniform_simulates_iid).2

private theorem seed_box (r : ℕ) (B : Fin r → Set ℝ) (hm : ∀ i,MeasurableSet (B i)) :
    seedLaw {z | ∀ i : Fin r,seeds z i∈B i} = ∏ i,seedLaw (B i) := by
  let b := fun i : ℕ => if h : i<r then B ⟨i,h⟩ else Set.univ
  have mb i (hi : i∈range r) : MeasurableSet (b i) := by simpa [b,mem_range.mp hi] using hm ⟨i,mem_range.mp hi⟩
  have eq : {z | ∀ i : Fin r,seeds z i∈B i} = seeds ⁻¹' Set.pi (↑(range r)) b := by
    ext z
    constructor
    · intro h i hi
      simpa [b,mem_range.mp hi] using h ⟨i,mem_range.mp hi⟩
    · intro h i
      have h' := h i (show i.val∈range r from mem_range.mpr i.isLt)
      simpa [b,i.isLt] using h'
  rw [eq,←Measure.map_apply seeds_m (MeasurableSet.pi (range r).countable_toSet mb),seeds_law,
    Measure.infinitePi_pi _ mb,←Fin.prod_univ_eq_prod_range (fun i => seedLaw (b i))]
  simp [b]

abbrev Raw (n m H : ℕ) := Option (Fin H × Cell n m)
abbrev Samples (n m H : ℕ) := Raw n m H → ℝ

def rawMarginal (E : CellLaws A c) : Raw n m H → Measure ℝ
  | none => seedLaw
  | some p => E.marginal p.2

instance (E : CellLaws A c) (a : Raw n m H) : IsProbabilityMeasure (rawMarginal E a) := by
  cases a with
  | none => exact (inferInstance : IsProbabilityMeasure seedLaw)
  | some p => exact E.probability p.2

def blockLaw (E : CellLaws A c) (H : ℕ) := Measure.pi (rawMarginal (H:=H) E)

instance (E : CellLaws A c) (H : ℕ) : IsProbabilityMeasure (blockLaw E H) := by unfold blockLaw; infer_instance

def input (H j : ℕ) (ω : Tape n m) : Samples n m H
  | none => seeds (ω none) j
  | some p => ω (some (j*H+p.1.val,p.2))

theorem input_m (H j : ℕ) : Measurable (input (n:=n) (m:=m) H j) := by
  apply measurable_pi_lambda
  intro a
  cases a with
  | none => exact (seeds_m.eval (a:=j)).comp (measurable_pi_apply none)
  | some p => exact measurable_pi_apply _

private def address (R H : ℕ) : Option (Fin R × (Fin H × Cell n m)) → Index n m
  | none => none
  | some (r,t,a) => some (r.val*H+t.val,a)

private theorem address_inj (R H : ℕ) : Injective (address (n:=n) (m:=m) R H) := by
  rintro (_|⟨r,t,a⟩) (_|⟨s,u,b⟩) eq
  · rfl
  · contradiction
  · contradiction
  · have h := congrArg Prod.fst (Option.some.inj eq)
    change (r:ℕ)*H+t.val = (s:ℕ)*H+u.val at h
    have hp := Nat.zero_lt_of_lt t.isLt
    have rows : r=s := Fin.ext (by simpa [Nat.add_comm _ t.val,Nat.add_comm _ u.val,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt t.isLt,Nat.div_eq_of_lt u.isLt] using congrArg (fun j=>j/H) h)
    subst s
    obtain rfl := Fin.ext (Nat.add_left_cancel h)
    obtain rfl := congrArg Prod.snd (Option.some.inj eq)
    rfl

private theorem raw_box (E : CellLaws A c) (R H : ℕ)
    (s : Option (Fin R × (Fin H × Cell n m)) → Set ℝ) (ms : ∀ i, MeasurableSet (s i)) :
    law E {ω | ∀ i, ω (address R H i) ∈ s i} =
      ∏ i,distribution E (address R H i) (s i) := by
  have mm : Measurable (fun ω : Tape n m => fun i => ω (address R H i)) := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have joint := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (address (n:=n) (m:=m) R H i)).aemeasurable)).mp
      ((independent_coordinates E).precomp (address_inj R H))
  have e : {ω : Tape n m | ∀ i, ω (address R H i)∈ s i} =
      (fun ω i => ω (address R H i)) ⁻¹' Set.univ.pi s := by ext; simp [Set.mem_pi]
  rw [e,←Measure.map_apply mm (MeasurableSet.univ_pi ms),joint,Measure.pi_pi]
  exact prod_congr rfl fun i _ => congrArg (fun ν : Measure ℝ => ν (s i)) (marginal_map E _)

theorem joint_inputs (E : CellLaws A c) (H R : ℕ) :
    MeasurePreserving (fun ω : Tape n m => fun r : Fin R => input H r ω)
      (law E) (Measure.pi fun _ : Fin R => blockLaw E H) := by
  let D := Fin R × Raw n m H
  let flat := fun (ω : Tape n m) (d : D) => input H d.1 ω d.2
  have mf : Measurable flat := measurable_pi_lambda _ fun d => (input_m H d.1).eval
  have mp : MeasurePreserving flat (law E) (Measure.pi fun d : D => rawMarginal E d.2) := by
    refine ⟨mf,(Measure.pi_eq ?_).symm⟩
    intro s ms
    let S := {z : ℝ | ∀ r : Fin R,seeds z r∈s (r,none)}
    have sm : MeasurableSet S := by
      simp only [S,Set.setOf_forall]
      exact .iInter fun r => seeds_m.eval (ms (r,none))
    let b := fun a : Option (Fin R × (Fin H × Cell n m)) => match a with
      | none => S
      | some (r,t) => s (r,some t)
    have mb i : MeasurableSet (b i) := by cases i with
      | none => exact sm
      | some x => exact ms _
    rw [Measure.map_apply mf (MeasurableSet.univ_pi ms)]
    have same : flat ⁻¹' Set.univ.pi s = {ω | ∀ i, ω (address R H i)∈b i} := by
      ext ω
      constructor
      · intro h z
        cases z with
        | none => exact fun r => h (r,none) (Set.mem_univ _)
        | some x => exact h (x.1,some x.2) (Set.mem_univ _)
      · rintro h ⟨r,(_|p)⟩ _
        · exact h none r
        · exact h (some (r,p))
    rw [same,raw_box E R H b mb,Fintype.prod_option,Fintype.prod_prod_type]
    have seed := seed_box R (fun r => s (r,none)) (fun r => ms _)
    change (seedLaw S)*(∏ r : Fin R,∏ j : Fin H×Cell n m,E.marginal j.2 (s (r,some j))) = _
    rw [seed]
    change _ = ∏ a : Fin R × Raw n m H,rawMarginal E a.2 (s a)
    rw [Fintype.prod_prod_type,←Finset.prod_mul_distrib]
    exact prod_congr rfl fun r _ => (Fintype.prod_option (fun j => rawMarginal E j (s (r,j)))).symm
  exact (MatrixGames.EquilibriumCertificates.NormalProjection.curry_cells
    (fun d : D => rawMarginal E d.2)).comp mp


/-- Embed one finite episode input into a tape. Reads after the horizon
receive zero and have no effect on the terminal record. -/
def blockTape (z : Samples n m H) : Tape n m
  | none => z none
  | some (t,a) => if h : t<H then z (some (⟨t,h⟩,a)) else 0

theorem blockTape_m : Measurable (blockTape (n:=n) (m:=m) (H:=H)) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | none => exact measurable_pi_apply _
  | some p =>
    rcases p with ⟨t,a⟩
    by_cases h : t<H
    · simpa only [blockTape,dif_pos h] using (measurable_pi_apply (some (⟨t,h⟩,a) : Raw n m H) : Measurable (fun z : Samples n m H => z _))
    · simp only [blockTape,dif_neg h]; exact measurable_const

private def localIndex (H : ℕ) : Raw n m H → Index n m
  | none => none
  | some (u,a) => some (u.val,a)

private theorem localIndex_inj (H : ℕ) : Injective (localIndex (n:=n) (m:=m) H) := by
  rintro (_|⟨s,a⟩) (_|⟨t,b⟩) h
  · rfl
  · contradiction
  · contradiction
  · have e := Option.some.inj h
    exact congrArg some (Prod.ext (Fin.ext (congrArg Prod.fst e)) (congrArg (fun p : ℕ×Cell n m => p.2) e))

private theorem local_law (E : CellLaws A c) (H : ℕ) :
    MeasurePreserving (fun ω : Tape n m => fun j => ω (localIndex H j)) (law E) (blockLaw E H) := by
  refine ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),?_⟩
  have joint := (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (show Measurable (fun ω : Tape n m => ω (localIndex H i)) from measurable_pi_apply _).aemeasurable)).mp
    ((independent_coordinates E).precomp (localIndex_inj H))
  refine joint.trans (congrArg Measure.pi (funext fun i => ?_))
  rcases i with _|⟨t,a⟩ <;> exact marginal_map E _

private theorem truncated_stage (P : Rule n m) (ω : Tape n m) (H t : ℕ) (ht : t≤H) :
    atStage P (blockTape (fun j => ω (localIndex H j))) t = atStage P ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hist := congrArg Prod.snd (ih (by omega))
    change history P (blockTape (fun j => ω (localIndex H j))) t = history P ω t at hist
    unfold atStage
    congr 1
    have read (a : Cell n m) : blockTape (fun j => ω (localIndex H j)) (some (t,a)) = ω (some (t,a)) := by
      change (if h : t<H then ω (localIndex H (some (⟨t,h⟩,a))) else 0) = _
      rw [dif_pos (by omega : t<H)]; rfl
    simp only [history]
    rw [hist,read]
    rfl

/-- A fresh finite episode has exactly the same terminal record law as the
original adaptive rule on its unrestricted observation tape. -/
theorem stage_law (P : Rule n m) (E : CellLaws A c) (H : ℕ) :
    MeasurePreserving (fun z : Samples n m H => atStage P (blockTape z) H) (blockLaw E H)
      ((law E).map (fun ω => atStage P ω H)) := by
  let Z := fun ω : Tape n m => fun j => ω (localIndex H j)
  let f := fun z : Samples n m H => atStage P (blockTape z) H
  have mf : Measurable f := (measurable_atStage P H).comp blockTape_m
  refine ⟨mf,?_⟩
  rw [←(local_law E H).map_eq,Measure.map_map mf (local_law E H).measurable]
  exact congrArg (Measure.map · (law E)) (funext fun ω => truncated_stage P ω H H le_rfl)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Renewal
