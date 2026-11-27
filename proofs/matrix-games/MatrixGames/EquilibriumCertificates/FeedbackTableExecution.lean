import MatrixGames.EquilibriumCertificates.PublicTreeSampling
import MatrixGames.EquilibriumCertificates.PublicFeedbackTable
import MatrixGames.EquilibriumCertificates.FiniteFeedbackMeasurability

/-! The converse realization: execute a public behavioral table inside a measurable finite program. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Function Set Behavioral ReportLottery
open scoped BigOperators
noncomputable section
variable {Y Ω : Type*} [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
variable [MeasurableSpace Ω] {n m N H : ℕ}

def nodeMove (c : PublicNode (Cell n m) n m N) (a : Kind (Cell n m)×Fin N) : Option (Report n m) ⊕ Cell n m :=
  match a.1 with
  | .inl true => .inl (some (c.report a.2))
  | .inl false => .inl none
  | .inr q => .inr q

def tailPath (p : PublicPath n m Y) := fun j => p (j+1)

def move (hN : 0<N) : {k : ℕ} → Public (Cell n m) Y n m N k → ℕ → ℝ → PublicPath n m Y → Option (Report n m) ⊕ Cell n m
  | _,.leaf c,0,u,_ => nodeMove c (sampled c hN u)
  | _,.step c _,0,u,_ => nodeMove c (sampled c hN u)
  | _,.leaf _,_+1,_,_ => .inl none
  | _,.step _ kids,j+1,u,p => match p 0 with
    | none => .inl none
    | some a => move hN (kids a.1 a.2) j u (tailPath p)

private theorem nodeMove_m (c : PublicNode (Cell n m) n m N) (hN : 0<N) :
    Measurable (fun u => nodeMove c (sampled c hN u)) := by
  classical
  intro s _
  have eq : (fun u => nodeMove c (sampled c hN u)) ⁻¹' s =
      ⋃ i : Kind (Cell n m)×Fin N, if nodeMove c i∈s then {u | sampled c hN u=i} else ∅ := by
    ext u; simp only [mem_preimage,mem_iUnion]
    constructor
    · intro h; exact ⟨sampled c hN u,by simp [h]⟩
    · rintro ⟨i,hi⟩; split at hi
      · exact (show sampled c hN u=i from hi) ▸ ‹nodeMove c i∈s›
      · contradiction
  rw [eq]
  apply MeasurableSet.iUnion; intro i
  by_cases h : nodeMove c i∈s
  · rw [if_pos h]; exact (sampled_fiber c hN i).1
  · rw [if_neg h]; exact MeasurableSet.empty

private theorem move_m (hN : 0<N) : ∀ {k} (T : Public (Cell n m) Y n m N k) (t : ℕ),
    Measurable (fun w : ℝ × PublicPath n m Y => move hN T t w.1 w.2) := by
  intro k T; induction T with
  | leaf c =>
    rintro (_|j)
    · exact (nodeMove_m c hN).comp measurable_fst
    · exact measurable_const
  | step c kids ih =>
    rintro (_|j)
    · exact (nodeMove_m c hN).comp measurable_fst
    · let W := ℝ×PublicPath n m Y
      let F (w : W) (v : Cell n m × Y) := move hN (kids v.1 v.2) j w.1 (tailPath w.2)
      have fm : Measurable (fun v : W × (Cell n m × Y) => F v.1 v.2) := by
        apply measurable_from_prod_countable; intro a
        let z : W → W := fun w => (w.1,tailPath w.2)
        have zm : Measurable z := (show Measurable (fun w : W => w.1) from measurable_fst).prodMk
          (measurable_pi_lambda _ fun i => (measurable_pi_apply (i+1)).comp (show Measurable (fun w : W => w.2) from measurable_snd))
        exact (ih a.1 a.2 j).comp zm
      simp only [move]
      have gm : Measurable (fun w : W => w.2 0) := (measurable_pi_apply _).comp measurable_snd
      convert optionCases (g:=fun w : W => w.2 0) (f:=fun _ : W => (Sum.inl none : Option (Report n m) ⊕ Cell n m)) (l:=F)
        gm measurable_const fm using 1
      funext w; cases h : w.2 0 <;> rfl

def execute (hN : 0<N) (T : Public (Cell n m) Y n m N H) :
    Program n m Y (seeds H) (Report n m) where
  choose t w := if h : t<H+1 then move hN T t (w.1 ⟨t,h⟩) w.2 else .inl none
  choose_m t := by
    by_cases h : t<H+1 <;> simp only [h,dif_pos,dif_neg]
    · let D := seeds H × PublicPath n m Y
      have mm : Measurable (fun w : D => (w.1 ⟨t,h⟩,w.2)) :=
        ((measurable_pi_apply _).comp (show Measurable (fun w : D => w.1) from measurable_fst)).prodMk measurable_snd
      exact (move_m hN T t).comp mm
    · exact measurable_const

private def consPath (a : Cell n m × Y) (p : PublicPath n m Y) : PublicPath n m Y
  | 0 => some a
  | j+1 => p j

omit [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] in
private theorem path_update (a : Cell n m × Y) (p : PublicPath n m Y) (j : ℕ) (v : Option (Cell n m×Y)) :
    consPath a (update p j v) = update (consPath a p) (j+1) v := by
  funext i; cases i with
  | zero => simp [consPath,update_of_ne]
  | succ i =>
    by_cases h : i=j
    · subst j; simp [consPath]
    · simp [consPath,update_of_ne h,h]

omit [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] in
private theorem cons_empty (a : Cell n m × Y) :
    consPath a (fun _ => none) = update (fun _ => none) 0 (some a) := by
  funext i; cases i <;> simp [consPath,update_of_ne]

omit [Fintype Y] [MeasurableSingletonClass Y] in
private theorem room (hN : 0<N) (P : Program n m Y Ω (Report n m)) (z : Ω) (b : Bins (Cell n m) Y) :
    ∀ {k} (T : Public (Cell n m) Y n m N k) (t : ℕ) (u : seeds k)
      (embed : PublicPath n m Y → PublicPath n m Y)
      (_ : ∀ h j v, embed (update h j v) = update (embed h) (t+j) v)
      (_ : ∀ j (hj : j<k+1) h, P.choose (t+j) (z,embed h) = move hN T j (u ⟨j,hj⟩) h),
      result b z (asTree P k t (embed (fun _ => none))) t = play hN b T u t := by
  intro k T; induction T with
  | leaf c =>
    intro t u emb ins actions
    have aa := actions 0 (by omega) (fun _ => none)
    simp only [add_zero,move] at aa
    change P.choose t (z,emb (fun _ => none))=nodeMove c (sampled c hN (u 0)) at aa
    rcases eq : sampled c hN (u 0) with ⟨tag,j⟩
    rcases tag with (f|q)
    · cases f <;> simp [asTree,result,privateNode,finish,kindOf,offerOf,play,reply,aa,eq,nodeMove]
    · simp [asTree,result,privateNode,finish,kindOf,offerOf,play,reply,aa,eq,nodeMove]
  | @step k c kids ih =>
    intro t u emb ins actions
    have aa := actions 0 (by omega) (fun _ => none)
    simp only [add_zero,move] at aa
    change P.choose t (z,emb (fun _ => none))=nodeMove c (sampled c hN (u 0)) at aa
    rcases eq : sampled c hN (u 0) with ⟨tag,j⟩
    rcases tag with (f|q)
    · cases f <;> simp [asTree,result,privateNode,finish,kindOf,offerOf,play,reply,aa,eq,nodeMove]
    · simp only [asTree,result,privateNode,finish,kindOf,offerOf,play,reply,aa,eq,nodeMove]
      cases out : b t q with
      | none => rfl
      | some y =>
        let A := (q,y)
        let emb' (p : PublicPath n m Y) := emb (consPath A p)
        have upd (h j v) : emb' (update h j v) = update (emb' h) (t+1+j) v := by
          rw [show emb' (update h j v)=emb (consPath A (update h j v)) from rfl,path_update,ins]
          rw [show t+(j+1)=t+1+j by omega]
        have act (j) (hj : j<k+1) (h) : P.choose ((t+1)+j) (z,emb' h) =
            move hN (kids q y) j (Fin.tail u ⟨j,hj⟩) h := by
          have E := actions (j+1) (by omega) (consPath A h)
          rw [show (t+1)+j=t+(j+1) by omega]
          exact E
        have ee : emb' (fun _ => none) = update (emb (fun _ => none)) t (some (q,y)) := by
          change emb (consPath A _) = _
          rw [cons_empty,ins,add_zero]
        simpa only [ee] using ih q y (t+1) (Fin.tail u) emb' upd act

theorem execute_record (hN : 0<N) (T : Public (Cell n m) Y n m N H) (z : seeds H)
    (b : Slots n m H→Option Y) :
    lastRecord (execute hN T) H z b = play hN (extend H b) T z 0 := by
  rw [←actual_record]
  exact room hN (execute hN T) z (extend H b) T 0 z id
    (fun h j v => by simp) (fun j hj h => by simp [execute,hj])

/-- Exact execution of the finite table by a measurable program with one
independent private uniform coordinate per level, including the terminal level. -/
theorem execute_probability (hN : 0<N) (T : Public (Cell n m) Y n m N H) (b : Slots n m H→Option Y)
    (p : Probe n m) (ε : ℝ) :
    (seedsLaw H).real {z | test p ε (lastRecord (execute hN T) H z b).1 (lastRecord (execute hN T) H z b).2}
      = probability (extend H b) p ε T 0 := by
  simp_rw [execute_record]
  exact (simulate_probability hN (extend H b) p ε T 0).2

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
