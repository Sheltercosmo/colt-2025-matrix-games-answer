import MatrixGames.EquilibriumCertificates.AdaptiveSharedDesign
import MatrixGames.EquilibriumCertificates.EmpiricalDiscoveryGate
import MatrixGames.EquilibriumCertificates.CyclicPayoffSampling

/-! # A fixed-duration search and validation episode

The first sweep selects a recommendation on a countable payoff grid. A new
shared integer design estimates all of its normalized deviations. -/

open EquilibriumCertificates
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.DiscoveryEpisode
open MeasureTheory ProbabilityTheory Real Set Finset CommonAnswer DiscoveryGate SharpPilot
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {ε : ℝ} (he : 0<ε) (τ : ℝ) (k : ℕ)

abbrev training (n m k : ℕ) := n*m*k
abbrev horizon (n m k : ℕ) := training n m k + SharedDesign.Len n m (training n m k)
abbrev J (n m : ℕ) := Fin n⊕Fin m

def coeff (h : Past) := vector (n:=n) (m:=m) ε he τ (Cyclic.estimate k h)
theorem coeff_m : Measurable (coeff (n:=n) (m:=m) he τ k) := (vector_m _ _ _).comp (Cyclic.estimate_measurable k)

def test (j : J n m) := SharedDesign.batch (training n m k) (1/τ^2) (coeff he τ k) (coeff_m he τ k) j

def pilot (h : Past) := Cyclic.estimate (n:=n) (m:=m) k (pastPrefix (training n m k) h)
omit [NeZero n] [NeZero m] in
theorem pilot_m : Measurable (pilot (n:=n) (m:=m) k) := (Cyclic.estimate_measurable k).comp (measurable_pastPrefix _)

def output (h : Past) := answer ε he τ (pilot (n:=n) (m:=m) k h)
theorem output_m : Measurable (output (n:=n) (m:=m) he τ k) := (answer_m _ _ _).comp (pilot_m k)

def reference (B : MatrixData n m) (j : J n m) :=
  deviationGain (vector ε he τ B j) (Function.uncurry (center τ B))

theorem reference_m (j : J n m) : Measurable (fun B => reference he τ B j) := by
  unfold reference deviationGain Function.uncurry
  exact Finset.measurable_sum _ fun i _ =>
    ((((vector_m ε he τ).eval (a:=j)).eval (a:=i))).mul (((center_m τ).eval (a:=i.1)).eval (a:=i.2))

def accept : Set Past := {h | enabled ε τ (pilot (n:=n) (m:=m) k h) ∧ ∀ j : J n m,
  (test he τ k j).readout (training n m k) h - reference he τ (pilot k h) j ≤ 1/2}

theorem accept_m : MeasurableSet (accept (n:=n) (m:=m) he τ k) := by
  unfold accept; rw [setOf_and,setOf_forall]
  exact ((enabled_m _ _).preimage (pilot_m k)).inter (.iInter fun j => measurableSet_le
    (((test he τ k j).measurable_readout _).sub ((reference_m he τ j).comp (pilot_m k))) measurable_const)

def policy : Rule n m where
  cell t h := if t<training n m k then Cyclic.visits t else
    if hz : t-training n m k<SharedDesign.Len n m (training n m k)
      then SharedDesign.cells (training n m k) (1/τ^2) (coeff he τ k) (pastPrefix (training n m k) h) ⟨t-training n m k,hz⟩
      else default
  halt _ _ := false
  advice _ _ := default
  halt_m _ := measurable_const
  advice_m _ := measurable_const
  cell_m t := by
    classical
    split_ifs with before z
    · exact measurable_const
    · exact (((test he τ k (Sum.inl 0 : J n m)).cell_m.eval (a:=⟨t-training n m k,z⟩))).comp (measurable_pastPrefix _)
    · exact measurable_const

private theorem runs (i : Fin (SharedDesign.Len n m (training n m k))) (h : Past) :
    (policy he τ k).cell (training n m k+i.val) h =
      SharedDesign.cells (training n m k) (1/τ^2) (coeff he τ k) (pastPrefix (training n m k) h) i := by
  simp [policy,Nat.not_lt.mpr (Nat.le_add_right _ _),i.isLt]

def danger (A : Fin n→Fin m→ℝ) : Set (Tape n m) := {ω | let P := policy (n:=n) (m:=m) he τ k
  let h := atStage P ω (training n m k); ∃ j,
    1/4 < |(test he τ k j).readout (training n m k) (atStage P ω (horizon n m k))-
      ∑ i,coeff he τ k h j i*A i.1 i.2|}

theorem danger_prob (hp : 0<τ) (hk : 0<k) {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    law E (danger he τ k A) ≤ ENNReal.ofReal ((n+m:ℝ)*2*exp (-(training n m k:ℝ)*τ^2/(64*c))) := by
  have tp : 0<training n m k := Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) hk
  have sm (h : Past) : SharedDesign.mass (coeff (n:=n) (m:=m) he τ k h)≤1/τ^2 := vector_mass ε he hp _
  have b := SharedDesign.family_tail tp (show 0<1/τ^2 by positivity) (coeff (n:=n) (m:=m) he τ k)
    (coeff_m he τ k) sm (policy he τ k) _ (runs he τ k) hc E (by norm_num : (0:ℝ)<1/4) univ MeasurableSet.univ
  simp only [Set.mem_univ,true_and,Set.preimage_univ,measure_univ,one_mul] at b
  refine b.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0≤((n:ℝ)+m)*2),ENNReal.ofReal_mul (by positivity : 0≤(n:ℝ)+m),
    ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_add (by positivity) (by positivity)]
  have algebra : -(1/4:ℝ)^2*(training n m k)/(4*(1/τ^2)*(c:ℝ))= -(training n m k:ℝ)*τ^2/(64*c) := by field_simp [hp.ne',(NNReal.coe_pos.mpr hc).ne']; ring_nf; simp
  rw [algebra]
  simp only [J,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,mul_assoc]

private theorem pilot_stage (ω : Tape n m) :
    pilot (n:=n) (m:=m) k (atStage (policy he τ k) ω (horizon n m k)) =
      Cyclic.estimate k (atStage (policy (n:=n) (m:=m) he τ k) ω (training n m k)) := by
  unfold pilot; rw [stage_prefix _ _ (Nat.le_add_right _ _)]

theorem bad_bound {A : Fin n→Fin m→ℝ} (hp : 0<τ) (hk : 0<k) {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    law E {ω | let h:=atStage (policy he τ k) ω (horizon n m k)
      h∈accept (n:=n) (m:=m) he τ k ∧ ¬Good A ε (output (n:=n) (m:=m) he τ k h).1 (output (n:=n) (m:=m) he τ k h).2} ≤
      ENNReal.ofReal ((n+m:ℝ)*2*exp (-(training n m k:ℝ)*τ^2/(64*c))) := by
  refine (measure_mono ?_).trans (danger_prob he τ k hp hk hc E)
  rintro ω ⟨⟨on,pass⟩,wrong⟩
  let P := policy (n:=n) (m:=m) he τ k
  let h := atStage P ω (horizon n m k)
  let B := pilot (n:=n) (m:=m) k h
  have enabled : DiscoveryGate.enabled ε τ B := on
  have invalid := invalid_shift (witness ε he τ B) he wrong
  obtain ⟨j,big⟩ := invalid
  have vv : vector ε he τ B j=normalizedDeviation (witness ε he τ B) j := by simp [vector,enabled]
  rw [←vv] at big
  have small := pass j
  change (test he τ k j).readout (training n m k) h - reference he τ B j ≤ 1/2 at small
  refine ⟨j,?_⟩
  change 1/4 < |(test he τ k j).readout (training n m k) h - ∑ i,coeff he τ k (atStage P ω (training n m k)) j i*A i.1 i.2|
  have cc : coeff he τ k (atStage P ω (training n m k)) j=vector ε he τ B j :=
    congrArg (fun b => vector ε he τ b j) (pilot_stage he τ k ω).symm
  rw [cc]
  change 1 ≤ (∑ i,vector ε he τ B j i*A i.1 i.2)-reference he τ B j at big
  apply lt_abs.mpr; right; linarith

theorem pilot_bound {A : Fin n→Fin m→ℝ} (hp : 0<τ) (hk : 0<k) {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    law E {ω | ¬cube (pilot k (atStage (policy he τ k) ω (horizon n m k))) (τ/8) A} ≤
      ENNReal.ofReal (((n:ℝ)*m)*2*exp (-(k:ℝ)*τ^2/(128*c))) := by
  let P := policy (n:=n) (m:=m) he τ k
  let R := {P with cell := fun t _ => Cyclic.visits t,cell_m := fun _ => measurable_const}
  have equal (ω : Tape n m) : ∀ t≤training n m k, history P ω t=history R ω t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have before : t<training n m k := by omega
      unfold history; rw [ih (by omega)]
      simp only [P,R,policy,if_pos before]
  have failure := Cyclic.cube_error R (fun _ _ => rfl) E hc hk (by positivity : 0≤τ/8)
  have sub : {ω | ¬cube (pilot k (atStage P ω (horizon n m k))) (τ/8) A} ⊆
      {ω | ¬cube A (τ/8) (Cyclic.estimate k (atStage R ω (training n m k)))} := by
    intro ω h near
    apply h
    rw [pilot_stage,show atStage P ω (training n m k)=atStage R ω (training n m k) from Prod.ext rfl (equal ω _ le_rfl)]
    exact cube_reverse near
  rw [←ofReal_measureReal (μ:=law E) (s:={ω | ¬cube (pilot k (atStage P ω (horizon n m k))) (τ/8) A})]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono sub).trans (failure.trans_eq ?_)
  have alg : -(k:ℝ)*(τ/8)^2/(2*c)= -(k:ℝ)*τ^2/(128*c) := by ring
  rw [alg,mul_assoc ((n:ℝ)*m)]

theorem reject_bound {A : Fin n→Fin m→ℝ} (x : StrictAnswer A ε) (hp : 0<τ) (hk : 0<k)
    (safe : DiscoveryGate.mass x*(2*τ)^2≤1) {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    law E {ω | atStage (policy (n:=n) (m:=m) he τ k) ω (horizon n m k)∉accept (n:=n) (m:=m) he τ k} ≤
      ENNReal.ofReal (((n:ℝ)*m)*2*exp (-(k:ℝ)*τ^2/(128*c))) +
      ENNReal.ofReal ((n+m:ℝ)*2*exp (-(training n m k:ℝ)*τ^2/(64*c))) := by
  let P := policy (n:=n) (m:=m) he τ k
  let F := {ω | ¬cube (pilot k (atStage P ω (horizon n m k))) (τ/8) A}
  have sub : {ω | atStage P ω (horizon n m k)∉accept (n:=n) (m:=m) he τ k} ⊆ F∪danger he τ k A := by
    intro ω no
    by_cases f : ω∈F
    · exact .inl f
    right
    by_contra quiet
    apply no
    let h := atStage P ω (horizon n m k)
    let B := pilot (n:=n) (m:=m) k h
    have near : cube B (τ/8) A := not_not.mp f
    refine ⟨activation hp x safe near,fun j => ?_⟩
    have small : |(test he τ k j).readout (training n m k) h -
        ∑ i, coeff he τ k (atStage P ω (training n m k)) j i*A i.1 i.2| ≤1/4 := by
      apply le_of_not_gt; exact fun z => quiet ⟨j,z⟩
    have cc : coeff he τ k (atStage P ω (training n m k)) j=vector ε he τ B j :=
      congrArg (fun b => vector ε he τ b j) (pilot_stage he τ k ω).symm
    rw [cc] at small
    have drift := true_drift he hp near j
    change |(∑ i, vector ε he τ B j i*A i.1 i.2)-reference he τ B j|≤1/4 at drift
    change (test he τ k j).readout (training n m k) h-reference he τ B j≤1/2
    linarith [(abs_le.mp small).2,(abs_le.mp drift).2]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add
    (pilot_bound he τ k hp hk hc E) (danger_prob he τ k hp hk hc E)))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.DiscoveryEpisode
