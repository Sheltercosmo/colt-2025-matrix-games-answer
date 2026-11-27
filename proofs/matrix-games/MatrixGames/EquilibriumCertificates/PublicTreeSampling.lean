import MatrixGames.EquilibriumCertificates.FiniteActionSampling

/-! Independent uniform coordinates implement all the public decision lotteries exactly. -/
namespace GameUniqueness.EquilibriumCertificates.Behavioral
open MeasureTheory Set Finset ReportLottery AdaptiveExperiment
open scoped BigOperators
noncomputable section
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
attribute [local instance] Classical.propDecidable
variable {Q Y : Type*} [Fintype Q] {n m N : ℕ}
abbrev seeds (k : ℕ) := Fin (k+1) → ℝ
def seedsLaw (k : ℕ) := Measure.pi (fun _ : Fin (k+1) => seedLaw)
instance (k : ℕ) : IsProbabilityMeasure (seedsLaw k) := by unfold seedsLaw; infer_instance

def reply (c : PublicNode Q n m N) (a : Kind Q×Fin N) (t : ℕ)
    (next : Q→ℕ×Option (Report n m)) : ℕ×Option (Report n m) := match a.1 with
  | .inl true => (t,some (c.report a.2))
  | .inl false => (t,none)
  | .inr q => next q

def play (hN : 0<N) (b : Bins Q Y) :
    {k : ℕ} → (T : Public Q Y n m N k) → seeds k → ℕ → ℕ×Option (Report n m)
  | _,.leaf c,u,t => reply c (sampled c hN (u 0)) t (fun _ => (t,none))
  | _,.step c kids,u,t => reply c (sampled c hN (u 0)) t (fun q => match b t q with
      | none => (t+1,none)
      | some y => play hN b (kids q y) (Fin.tail u) (t+1))

private theorem split_frame_m {I Z : Type*} [Fintype I] [MeasurableSpace Z] (f : ℝ→I)
    (fm : ∀ i, MeasurableSet {u | f u=i}) (U : I→Set Z) (um : ∀ i,MeasurableSet (U i)) :
    MeasurableSet {z : Z×ℝ | z.1∈U (f z.2)} := by
  have eq : {z : Z×ℝ | z.1∈U (f z.2)}=⋃ i,(U i) ×ˢ {u : ℝ | f u=i} := by ext z; simp
  rw [eq]; exact MeasurableSet.iUnion fun i => (um i).prod (fm i)

private theorem head_split {k : ℕ} (c : PublicNode Q n m N) (hN : 0<N)
    (U : Kind Q×Fin N → Set (Fin k → ℝ)) (um : ∀ a,MeasurableSet (U a)) :
    MeasurableSet {u : seeds k | Fin.tail u∈U (sampled c hN (u 0))} ∧
    (seedsLaw k).real {u | Fin.tail u∈U (sampled c hN (u 0))}
      = ∑ a, (c.lottery.mass a.1/N)*(Measure.pi fun _ : Fin k => seedLaw).real (U a) := by
  let J (u : seeds k) := (Fin.tail u, u 0)
  have jp : MeasurePreserving J (seedsLaw k) ((Measure.pi fun _ : Fin k => seedLaw).prod seedLaw) := by
    simpa only [J,Fin.tail_def,Fin.zero_succAbove] using (iid_delete_chart seedLaw (0 : Fin (k+1)))
  let E := {z : (Fin k→ℝ)×ℝ | z.1∈U (sampled c hN z.2)}
  have em : MeasurableSet E := split_frame_m _ (fun a => (sampled_fiber c hN a).1) U um
  refine ⟨jp.measurable em,?_⟩
  change (seedsLaw k).real (J ⁻¹' E) = _
  rw [measureReal_def,jp.measure_preimage em.nullMeasurableSet]
  change (Measure.prod _ _).real E = _
  rw [show (Measure.prod _ _).real E=_ from fiber_product _ _ (fun a => (sampled_fiber c hN a).1) U um]
  simp_rw [(sampled_fiber c hN _).2]

private theorem avg_report (c : PublicNode Q n m N) (hN : 0<N) (p : Probe n m) (ε : ℝ) (t : ℕ) :
    (∑ j, if test p ε t (some (c.report j)) then (1:ℝ) else 0)/N = directScore p ε t c := by
  classical
  cases p with
  | failure A => rfl
  | metadata h => cases s : h t true <;> simp [directScore,test,s,show (N:ℝ)≠0 by positivity]

private theorem collect (c : PublicNode Q n m N) (hN : 0<N) (p : Probe n m) (ε : ℝ) (t : ℕ)
    (next : Q→ℝ) :
    (∑ a : Kind Q×Fin N, (c.lottery.mass a.1/N)*
      (match a.1 with
        | .inl true => if test p ε t (some (c.report a.2)) then (1:ℝ) else 0
        | .inl false => deferScore p ε t
        | .inr q => next q)) = mix c p ε t next := by
  classical
  rw [Fintype.sum_prod_type,mix]
  apply sum_congr rfl
  rintro (f|q) _
  · cases f
    · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
    · simp only [←mul_sum,←avg_report c hN p ε t]
      ring
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp

open Classical in
private theorem node_exact {k : ℕ} (c : PublicNode Q n m N) (hN : 0<N)
    (p : Probe n m) (ε : ℝ) (t : ℕ) (f : Q→(Fin k→ℝ)→ℕ×Option (Report n m)) (g : Q→ℝ)
    (hm : ∀ q,MeasurableSet {v | test p ε (f q v).1 (f q v).2})
    (hp : ∀ q,(Measure.pi fun _ : Fin k => seedLaw).real {v | test p ε (f q v).1 (f q v).2}=g q) :
    let e (u : seeds k) := reply c (sampled c hN (u 0)) t (fun q => f q (Fin.tail u))
    MeasurableSet {u | test p ε (e u).1 (e u).2} ∧
      (seedsLaw k).real {u | test p ε (e u).1 (e u).2}=mix c p ε t g := by
  let U (a : Kind Q×Fin N) := {v : Fin k→ℝ | test p ε (reply c a t (fun q => f q v)).1 (reply c a t (fun q => f q v)).2}
  have um (a) : MeasurableSet (U a) := by
    rcases a with ⟨h,j⟩; rcases h with (b|q)
    · cases b <;> exact MeasurableSet.const (test p ε t _)
    · exact hm q
  have split := head_split c hN U um
  refine ⟨split.1,split.2.trans ?_⟩
  apply Eq.trans _ (collect c hN p ε t g)
  apply sum_congr rfl
  rintro ⟨tag,i⟩ _
  congr 1
  rcases tag with (b|q)
  · cases b
    · by_cases z : test p ε t none <;> simp [U,reply,deferScore,z]
    · by_cases z : test p ε t (some (c.report i)) <;> simp [U,reply,z]
  · exact hp q

theorem simulate_probability (hN : 0<N) (b : Bins Q Y) (p : Probe n m) (ε : ℝ) :
    ∀ {k} (T : Public Q Y n m N k) (t : ℕ),
    let r (u : seeds k) := play hN b T u t
    MeasurableSet {u | test p ε (r u).1 (r u).2} ∧
      (seedsLaw k).real {u | test p ε (r u).1 (r u).2} = probability b p ε T t := by
  classical
  intro k T; induction T with
  | leaf c =>
    intro t; simp only [play,probability]
    apply node_exact c hN p ε t (fun _ _ => (t,none)) (fun _ => deferScore p ε t)
    · exact fun _ => MeasurableSet.const (test p ε t none)
    · intro q; by_cases h : test p ε t none <;> simp [deferScore,h]
  | step c kids ih =>
    intro t; simp only [play,probability]
    apply node_exact c hN p ε t
      (fun q v => match b t q with | none => (t+1,none) | some y => play hN b (kids q y) v (t+1))
    · intro q; cases eq : b t q <;> simp only [eq]
      · exact MeasurableSet.const (test p ε (t+1) none)
      · exact (ih _ _ _).1
    · intro q; cases eq : b t q <;> simp only [eq]
      · by_cases h : test p ε (t+1) none <;> simp [deferScore,h]
      · exact (ih _ _ _).2

end
end GameUniqueness.EquilibriumCertificates.Behavioral
