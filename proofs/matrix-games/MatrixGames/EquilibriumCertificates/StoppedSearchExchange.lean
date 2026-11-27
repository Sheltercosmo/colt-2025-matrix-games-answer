import MatrixGames.EquilibriumCertificates.HiddenMarkSearch

/-! # Exchanging marks before the first stopping time

Cells may share a tag, so observing either member of a marked pair counts
as a discovery. The two experiments in an exchange can stop at different
times. Until a distinguishing observation they have identical decisions.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n m r k : ℕ} {I : Type*} [DecidableEq I]

def endTime (P : Rule n m) (A : Board n m) (z : ℝ) : ℕ := by
  classical exact if ex : ∃ t, stops P t (exactTape A z) then Nat.find ex else 0

theorem first_end {P : Rule n m} {A : Board n m} {z : ℝ} (ex : ∃ t, stops P t (exactTape A z)) :
    firstStop P (endTime P A z) (exactTape A z) := by
  classical
  simp only [endTime,dif_pos ex]
  exact ⟨Nat.find_spec ex,fun j => Nat.find_min ex j.isLt⟩

def tags (P : Rule n m) (A : Board n m) (z : ℝ) (tag : Cell n m → Option I) :=
  (seen P A z (endTime P A z)).image tag

def hitTag (P : Rule n m) (tag : Cell n m → Option I) (A : Board n m) (z : ℝ) (i : I) :=
  some i ∈ tags P A z tag

theorem hitTag_iff (P : Rule n m) (tag : Cell n m → Option I) (A : Board n m) (z : ℝ) (i : I) :
    hitTag P tag A z i ↔ ∃ u : Fin (endTime P A z), tag (probe P A z u)=some i := by
  simp [hitTag,tags,seen]

def output (P : Rule n m) (A : Board n m) (z : ℝ) :=
  P.advice (endTime P A z) (atStage P (exactTape A z) (endTime P A z))

private theorem transfer {P : Rule n m} {tag : Cell n m → Option I} {A B : Board n m} {z : ℝ}
    {x y : I} (exA : ∃ t, stops P t (exactTape A z)) (exB : ∃ t, stops P t (exactTape B z))
    (locality : ∀ a, tag a≠some x → tag a≠some y → A a.1 a.2=B a.1 a.2)
    (avoidA : ¬hitTag P tag A z x) (avoidB : ¬hitTag P tag B z y) :
    (∀ i, hitTag P tag A z i ↔ hitTag P tag B z i) ∧ output P A z = output P B z := by
  let a := endTime P A z
  let b := endTime P B z
  have eq t (ha : t≤a) (hb : t≤b) : atStage P (exactTape A z) t = atStage P (exactTape B z) t := by
    apply histories_agree
    intro s hs pe
    have na : tag (probe P A z s)≠some x := fun h => avoidA ((hitTag_iff ..).mpr ⟨⟨s,hs.trans_le ha⟩,h⟩)
    have nb : tag (probe P B z s)≠some y := fun h => avoidB ((hitTag_iff ..).mpr ⟨⟨s,hs.trans_le hb⟩,h⟩)
    rw [←pe] at nb ⊢
    exact locality _ na nb
  have fa := first_end exA
  have fb := first_end exB
  have ends : a=b := by
    rcases lt_trichotomy a b with h|h|h
    · apply False.elim (fb.2 ⟨a,h⟩ ?_); change P.halt a _ = true; rw [←eq a le_rfl h.le]; exact fa.1
    · exact h
    · apply False.elim (fa.2 ⟨b,h⟩ ?_); change P.halt b _ = true; rw [eq b h.le le_rfl]; exact fb.1
  constructor
  · intro i
    rw [hitTag_iff,hitTag_iff]
    change (∃ s : Fin a, _) ↔ ∃ s : Fin b, _
    constructor
    · rintro ⟨s,hs⟩
      refine ⟨⟨s,s.isLt.trans_eq ends⟩,?_⟩
      simpa only [probe,eq s s.isLt.le (s.isLt.le.trans ends.le)] using hs
    · rintro ⟨s,hs⟩
      refine ⟨⟨s,s.isLt.trans_eq ends.symm⟩,?_⟩
      simpa only [probe,eq s (s.isLt.le.trans ends.ge) s.isLt.le] using hs
  · change P.advice a _ = P.advice b _
    rw [eq a le_rfl ends.le,ends]

private def swap (i : Fin r) : Marks r k × Fin k ≃ Marks r k × Fin k where
  toFun x := (update x.1 i x.2,x.1 i)
  invFun x := (update x.1 i x.2,x.1 i)
  left_inv x := by simp [update_idem]
  right_inv x := by simp [update_idem]

/-- Mark discoveries in ordinary rows charge at most two queries per column
on average; the secret row may follow a different, uncharged payoff rule. -/
theorem stopped_ordinary_discoveries (P : Rule n m) (tag : Cell n m → Option (Fin r × Fin k))
    (A : Marks r k → Board n m) (s : Fin r) (z : ℝ) (halts : ∀ M, ∃ t, stops P t (exactTape (A M) z))
    (changeMark : ∀ M i v, i≠s → ∀ a, tag a≠some (i,M i) → tag a≠some (i,v) →
      A M a.1 a.2=A (update M i v) a.1 a.2) :
    k*(∑ M : Marks r k, ∑ i : Fin r, if i≠s ∧ hitTag P tag (A M) z (i,M i) then 1 else 0) ≤
      2*∑ M, endTime P (A M) z := by
  classical
  let F (M : Marks r k) (i : Fin r) (v : Fin k) : ℕ :=
    if i≠s ∧ hitTag P tag (A M) z (i,v) then 1 else 0
  have inc (i : Fin r) (x : Marks r k × Fin k) :
      F x.1 i (x.1 i) ≤ F x.1 i x.2 + F (swap i x).1 i (swap i x).2 := by
    by_cases d : i=s
    · simp [F,d]
    by_cases h : hitTag P tag (A x.1) z (i,x.1 i)
    · by_cases yes : hitTag P tag (A x.1) z (i,x.2)
      · simp [F,d,yes,h]
      · have found : hitTag P tag (A (update x.1 i x.2)) z (i,x.1 i) := by
          by_contra no
          have tr := transfer (halts x.1) (halts (update x.1 i x.2))
            (fun a hv hj => changeMark x.1 i x.2 d a hj hv) yes no
          exact no ((tr.1 _).mp h)
        simp [F,d,h,swap,found]
    · simp [F,d,h]
  have row i : k*(∑ M : Marks r k,F M i (M i)) ≤ 2*∑ M : Marks r k, ∑ v, F M i v := by
    have a := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => inc i x)
    rw [Finset.sum_add_distrib,(swap i).sum_comp (fun x => F x.1 i x.2)] at a
    simpa only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,←Finset.mul_sum,←two_mul] using a
  have one M : (∑ i, ∑ v, F M i v) ≤ endTime P (A M) z := by
    rw [←Fintype.sum_prod_type (fun b : Fin r × Fin k => F M b.1 b.2)]
    change (∑ b : Fin r × Fin k, if b.1≠s ∧ hitTag P tag (A M) z b then 1 else 0) ≤ _
    rw [Finset.sum_boole]
    apply (Finset.card_le_card_of_injOn (t:=tags P (A M) z tag) (@some (Fin r × Fin k))
      (by intro a ha; exact (Finset.mem_filter.mp ha).2.2) (fun _ _ _ _ h => Option.some.inj h)).trans
    exact Finset.card_image_le.trans (seen_card ..)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_comm] at all
  apply all.trans
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i M => ∑ v, F M i v)]
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun M _ => one M)

/-- Replacing a single tagged pair changes neither discoveries nor the final
answer unless that pair was queried on the reference path. -/
theorem planted_unchanged {P : Rule n m} {tag : Cell n m → Option I} {A B : Board n m} {z : ℝ}
    {x : I} (exA : ∃ t, stops P t (exactTape A z)) (exB : ∃ t, stops P t (exactTape B z))
    (locality : ∀ a, tag a≠some x → A a.1 a.2=B a.1 a.2) (avoidA : ¬hitTag P tag A z x) :
    (∀ i, hitTag P tag A z i ↔ hitTag P tag B z i) ∧ output P A z = output P B z := by
  have noB : ¬hitTag P tag B z x := by
    intro h
    have f := first_end exA
    have eq t (ht : t≤endTime P A z) : atStage P (exactTape A z) t = atStage P (exactTape B z) t := by
      apply histories_agree
      intro u hu matchCell
      rw [←matchCell]
      exact locality _ (fun hh => avoidA ((hitTag_iff ..).mpr ⟨⟨u,hu.trans_le ht⟩,hh⟩))
    have bound : endTime P B z ≤ endTime P A z := by
      classical
      have stop : stops P (endTime P A z) (exactTape B z) := by
        change P.halt _ _ = true; rw [←eq _ le_rfl]; exact f.1
      simp only [endTime,dif_pos exB]; exact Nat.find_min' exB stop
    obtain ⟨j,hj⟩ := (hitTag_iff ..).mp h
    apply avoidA ((hitTag_iff ..).mpr ⟨⟨j,j.isLt.trans_le bound⟩,?_⟩)
    simpa only [probe,eq j (j.isLt.le.trans bound)] using hj
  exact transfer exA exB (fun a h _ => locality a h) avoidA noB

/-- For each discovered reference row i and other secret row t, one of the
two planted experiments discovers the other row. The factor two counts both
orders of the pair; no truncation in query count or success probability is
needed. -/
theorem reference_to_planted (P : Rule n m) (tag : Cell n m → Option (Fin r × Fin k))
    (B : Board n m) (D : Fin r → Board n m) (M : Marks r k) (z : ℝ)
    (ref : ∃ t, stops P t (exactTape B z)) (halts : ∀ i, ∃ t, stops P t (exactTape (D i) z))
    (plant : ∀ i a, tag a≠some (i,M i) → B a.1 a.2=D i a.1 a.2) :
    (r-1)*(∑ i : Fin r, if hitTag P tag B z (i,M i) then 1 else 0) ≤
      2*(∑ s : Fin r, ∑ i : Fin r, if i≠s ∧ hitTag P tag (D s) z (i,M i) then 1 else 0) := by
  classical
  let H (s i : Fin r) : ℕ := if i≠s ∧ hitTag P tag (D s) z (i,M i) then 1 else 0
  have each i s : (if i≠s ∧ hitTag P tag B z (i,M i) then 1 else 0) ≤ H s i+H i s := by
    by_cases h : i≠s ∧ hitTag P tag B z (i,M i)
    · by_cases y : hitTag P tag (D s) z (i,M i)
      · simp [H,h,h.1,y]
      · have yes : hitTag P tag (D i) z (s,M s) := by
          by_contra no
          have eq := transfer (halts s) (halts i)
            (fun a hi hs => (plant s a hs).symm.trans (plant i a hi)) y no
          have ns : ¬hitTag P tag (D s) z (s,M s) := fun h => no ((eq.1 _).mp h)
          have same := planted_unchanged (halts s) ref (fun a hn => (plant s a hn).symm) ns
          exact y ((same.1 _).mpr h.2)
        simp [H,h,h.1,Ne.symm h.1,yes]
    · simp [h]
  have sum i : (∑ s : Fin r, if i≠s ∧ hitTag P tag B z (i,M i) then 1 else 0) =
      (r-1)*(if hitTag P tag B z (i,M i) then 1 else 0) := by
    by_cases h : hitTag P tag B z (i,M i)
    · simp [h,Finset.sum_ite,Finset.filter_ne,Finset.card_erase_of_mem]
    · simp [h]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun s _ => each i s))
  simp_rw [sum,Finset.sum_add_distrib] at h
  rw [←Finset.mul_sum,Finset.sum_comm (f:=fun i s => H s i),←two_mul] at h
  exact h

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

