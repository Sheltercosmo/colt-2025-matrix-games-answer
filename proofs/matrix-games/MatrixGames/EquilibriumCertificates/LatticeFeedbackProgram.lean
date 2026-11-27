import MatrixGames.EquilibriumCertificates.MatrixGameLatticeValue
import MatrixGames.EquilibriumCertificates.FiniteFeedbackRisk
import MatrixGames.EquilibriumCertificates.FeedbackReconstruction

/-! # Executing and encoding a full lattice plan in the noisy-game rule interface -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Function FiniteExperiment FiniteExperiment.Lattice
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]
abbrev GamePlan (n m : ℕ) := Plan (Cell n m) ℤ (SimplexReport n m)
abbrev GameHistory (n m : ℕ) := PublicHistory (Cell n m) ℤ

def asAnswer (o : SimplexReport n m) : Answer n m := (o.1.val,o.2.val)

def repairedSide {s : ℕ} [NeZero s] (x : Fin s→ℝ) : ↥(stdSimplex ℝ (Fin s)) := by
  classical
  exact if h : x∈stdSimplex ℝ (Fin s) then ⟨x,h⟩ else (Classical.choice (simplexReportNonempty (n:=s) (m:=s))).1

theorem repairedSide_m {s : ℕ} [NeZero s] :
    Measurable (repairedSide (s:=s)) := by
  classical
  apply Measurable.subtype_mk
  let z := (Classical.choice (simplexReportNonempty (n:=s) (m:=s))).1.val
  have eq : (fun x : Fin s→ℝ => (repairedSide x).val)=(stdSimplex ℝ (Fin s)).piecewise id (fun _ => z) := by
    funext x; by_cases h : x∈stdSimplex ℝ (Fin s) <;> simp [repairedSide,h,Set.piecewise,z]
  change Measurable (fun x : Fin s→ℝ => (repairedSide x).val)
  rw [eq]
  exact Measurable.piecewise (isClosed_stdSimplex _).measurableSet measurable_id measurable_const

def repair (x : Answer n m) : SimplexReport n m := (repairedSide x.1,repairedSide x.2)

theorem repair_m : Measurable (repair (n:=n) (m:=m)) :=
  (repairedSide_m.comp measurable_fst).prodMk (repairedSide_m.comp measurable_snd)

theorem repair_preserves_good {A : Fin n→Fin m→ℝ} {x : Answer n m} {ε : ℝ} (g : Good A ε x.1 x.2) :
    Good A ε (repair x).1.val (repair x).2.val := by
  have p : x.1∈stdSimplex ℝ (Fin n) := g.1
  have q : x.2∈stdSimplex ℝ (Fin m) := g.2.1
  simpa [repair,repairedSide,p,q] using g

def publicPath (h : GameHistory n m) : PublicPath n m ℤ := fun t => h[t]?

def historyList (t : ℕ) (s : PublicPath n m ℤ) : GameHistory n m :=
  (List.ofFn fun j : Fin t => s j.val).filterMap id

omit [NeZero n] [NeZero m] in
theorem list_of_publicPath (h : GameHistory n m) : historyList h.length (publicPath h)=h := by
  have eq : (fun j : Fin h.length => publicPath h j.val) = fun j => some (h.get j) := by
    funext j; simp [publicPath,j.isLt]
  simp [historyList,eq,←List.map_ofFn,List.ofFn_get]

omit [NeZero n] [NeZero m] in
theorem publicPath_snoc (h : GameHistory n m) (a : Cell n m) (y : ℤ) :
    update (publicPath h) h.length (some (a,y))=publicPath (h++[(a,y)]) := by
  funext t
  by_cases ht : t<h.length
  · simp [publicPath,update_of_ne (Nat.ne_of_lt ht),List.getElem?_append_left ht]
  · rw [show publicPath (h++[(a,y)]) t=[(a,y)][t-h.length]? from List.getElem?_append_right (by omega)]
    by_cases eq : t=h.length
    · subst t; simp
    · have d : t-h.length≠0 := by omega
      simp [publicPath,update_of_ne eq,List.getElem?_eq_none (by omega : h.length≤t),
        List.getElem?_eq_none (by simp;omega : [(a,y)].length≤t-h.length)]

/-- Every private plan queried at its recorded history defines a measurable
finite-feedback program. At the horizon it abstains without charge. -/
def planProgram (H : ℕ) : Program n m ℤ (GamePlan n m) (Answer n m) where
  choose t w := if t<H then
      (w.1 (historyList t w.2)).elim (fun o => .inl (some (asAnswer o))) Sum.inr
    else .inl none
  choose_m t := by
    classical
    split
    · let F := fun (u : Fin t→Option (Cell n m×ℤ)) => (List.ofFn u).filterMap id
      have sel : Measurable (fun x : GamePlan n m×PublicPath n m ℤ => (x.1 (historyList t x.2))) := by
        let ev : GamePlan n m × (Fin t→Option (Cell n m×ℤ)) → SimplexReport n m⊕Cell n m :=
          fun x => x.1 (F x.2)
        have mev : Measurable ev := measurable_from_prod_countable fun j => measurable_pi_apply (F j)
        exact mev.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).comp measurable_snd))
      have raw : Measurable (asAnswer (n:=n) (m:=m)) :=
        (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
      exact ((measurable_inl.comp (some_m.comp raw)).sumElim measurable_inr).comp sel
    · exact measurable_const

/-- Compiling a real-data rule into contingent plans uses the reconstructed
observation at every previous public query and the original private seed. -/
def reconstructedPlan {Ω : Type*} [MeasurableSpace Ω] (P : Rule n m) (D : Reconstruction n m ℤ Ω)
    (z : Ω) (h : GameHistory n m) : SimplexReport n m⊕Cell n m :=
  let past := decodePast D z (publicPath h)
  if P.halt h.length past then .inl (repair (P.advice h.length past)) else .inr (P.cell h.length past)

theorem reconstructedPlan_m {Ω : Type*} [MeasurableSpace Ω] (P : Rule n m) (D : Reconstruction n m ℤ Ω) :
    Measurable (reconstructedPlan P D) := by
  apply measurable_pi_lambda; intro h
  have md := (decodePast_m D).comp (measurable_id.prodMk (measurable_const (a:=publicPath h)))
  exact (measurable_inl.comp (repair_m.comp ((P.advice_m _).comp md))).ite
    (((P.halt_m _).comp md) (measurableSet_singleton true)) (measurable_inr.comp ((P.cell_m _).comp md))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
