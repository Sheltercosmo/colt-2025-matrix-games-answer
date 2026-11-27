import MatrixGames.SupportHammingBalls

/-! Borel families of candidate support masks selected solely from the
retained entries. Cardinality truncation makes an entropy bound hold even
on exceptional boards, without conditioning on those boards. -/
namespace GameUniqueness.DeletedFeasibleGeometry
open MeasureTheory Set Filter Real Finset ActualDeletion ActualSupport RowDeletionExclusion
open scoped Classical Topology symmDiff

local instance {N : ℕ} : MeasurableSpace (Finset (Finset (Fin N))) := ⊤
local instance {N : ℕ} : DiscreteMeasurableSpace (Finset (Finset (Fin N))) := ⟨fun _ => trivial⟩

noncomputable def family {N : ℕ} (z : Flat N N) (T active : Finset (Fin N))
    (b e : ℝ) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun S => (S.card:ℝ)≤(1/2+e)*N ∧
    ∃ w∈feasible z T b, support w ⊆ S∩active

theorem mem_family {N : ℕ} {z : Flat N N} {T active S : Finset (Fin N)} {b e : ℝ} :
    S∈family z T active b e ↔ (S.card:ℝ)≤(1/2+e)*N ∧
      ∃ w∈feasible z T b, support w ⊆ S∩active := by simp [family]

/-- Only coordinates outside T and in active can influence the family. -/
theorem family_congr {N : ℕ} {z z' : Flat N N} (T active : Finset (Fin N)) (b e : ℝ)
    (agree : ∀ i∉T, ∀ j∈active, z (i,j)=z' (i,j)) : family z T active b e=family z' T active b e := by
  have eq (w : Fin N → ℝ) (hw : IsStrategy w) (hs : support w ⊆ active) (i) (hi : i∉T) :
      rowPay (readBoard z) w i=rowPay (readBoard z') w i := by
    apply Finset.sum_congr rfl
    intro j _
    change z (i,j)*w j=z' (i,j)*w j
    by_cases hj : j∈active
    · rw [agree i hi j hj]
    · have zero : w j=0 := le_antisymm (le_of_not_gt (fun pos => hj (hs (mem_filter.mpr ⟨mem_univ _,pos⟩)))) (hw.1 j)
      rw [zero,mul_zero,mul_zero]
  ext S
  rw [mem_family,mem_family]
  constructor <;> rintro ⟨cap,w,hw,hs⟩ <;> refine ⟨cap,w,⟨hw.1,fun i hi => ?_⟩,hs⟩
  · rw [←eq w hw.1 (hs.trans inter_subset_right) i hi]; exact hw.2 i hi
  · rw [eq w hw.1 (hs.trans inter_subset_right) i hi]; exact hw.2 i hi

theorem closed_label {N : ℕ} (T active S : Finset (Fin N)) (b e : ℝ) :
    IsClosed {z : Flat N N | S∈family z T active b e} := by
  by_cases cap : (S.card:ℝ) ≤ (1/2+e)*N
  · let K := stdSimplex ℝ (Fin N)
    let V := Flat N N × K
    let pay (i : Fin N) (v : V) := rowPay (readBoard v.1) v.2.val i
    let Q : Set V := (⋂ i∉T, {v | pay i v ≤ b/sqrt N}) ∩
      (⋂ j∉S∩active, {v : V | v.2.val j=0})
    have cp (i : Fin N) : Continuous (pay i) :=
      continuous_finset_sum _ fun j _ => ((continuous_apply (i,j)).comp continuous_fst).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
    have cq : IsClosed Q := (isClosed_biInter fun i _ => isClosed_le (cp i) continuous_const).inter
      (isClosed_biInter fun j _ => isClosed_eq
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
    have eq : {z : Flat N N | S∈family z T active b e} = Prod.fst '' Q := by
      ext z
      constructor
      · intro h
        obtain ⟨_,w,hw,hs⟩ := mem_family.mp h
        refine ⟨(z,⟨w,hw.1⟩),?_,rfl⟩
        simp only [Q,mem_inter_iff,mem_iInter,mem_setOf_eq]
        exact ⟨hw.2,fun j hj => le_antisymm (le_of_not_gt
          (fun pos => hj (hs (Finset.mem_filter.mpr ⟨mem_univ _,pos⟩)))) (hw.1.1 j)⟩
      · rintro ⟨v,h,rfl⟩
        simp only [Q,mem_inter_iff,mem_iInter,mem_setOf_eq] at h
        refine mem_family.mpr ⟨cap,v.2.val,⟨v.2.property,h.1⟩,?_⟩
        intro j hj
        exact Classical.byContradiction fun hh => ((Finset.mem_filter.mp hj).2 : 0<v.2.val j).ne' (h.2 j hh)
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ cq
  · convert isClosed_empty (X:=Flat N N) using 1
    ext z
    exact ⟨fun h => (cap (mem_family.mp h).1).elim,False.elim⟩

theorem measurable_family {N : ℕ} (T active : Finset (Fin N)) (b e : ℝ) :
    Measurable (fun z : Flat N N => family z T active b e) := by
  apply measurable_to_countable'
  intro U
  let E (S : Finset (Fin N)) := {z : Flat N N | S∈family z T active b e}
  have m (S) : MeasurableSet (E S) := (closed_label T active S b e).measurableSet
  have eq : (fun z : Flat N N => family z T active b e) ⁻¹' {U} =
      ⋂ S, if S∈U then E S else (E S)ᶜ := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,mem_iInter]
    constructor
    · intro h S
      by_cases hs : S∈U <;> simp [hs,E,h]
    · intro h
      ext S
      specialize h S
      by_cases hs : S∈U <;> simpa [hs,E] using h
  rw [eq]
  exact MeasurableSet.iInter fun S => by split_ifs <;> first | exact m S | exact (m S).compl

/-- The same constants control every possible deleted and active mask. -/
theorem family_budget (κ : ℝ) (hk : 0<κ) :
    ∃ e>0, ∃ η>0, ∀ (n r : ℕ) (z : Flat (n+1) (n+1)) (T active : Finset (Fin (n+1))) (b : ℝ),
    0≤b → T.card≤r → z∉badAfter n η b r →
      ((family z T active b e).card:ℝ) ≤ exp (κ*(n+1:ℕ)) := by
  obtain ⟨δ,hδ,entropy⟩ := small_entropy κ hk
  let e := δ/4
  have he : 0<e := by dsimp [e]; positivity
  obtain ⟨τ,hτ,η,hη,ball⟩ := local_ball e he
  refine ⟨e,he,η,hη,?_⟩
  intro n r z T active b hb hr hz
  let N := n+1
  by_cases non : (feasible z T b).Nonempty
  · obtain ⟨x,hx⟩ := non
    let d := ⌊δ*(N:ℝ)⌋₊
    have inc : family z T active b e ⊆ maskBall (heavy x τ) d := by
      intro S hs
      obtain ⟨cap,y,hy,hS⟩ := mem_family.mp hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ S,?_⟩
      change (S ∆ heavy x τ).card ≤ ⌊δ*(N:ℝ)⌋₊
      apply Nat.le_floor
      simpa only [e,show (4:ℝ)*(δ/4)=δ by ring] using
        ball n r z T b hb hr hz x hx y hy S (hS.trans Finset.inter_subset_left) cap
    exact (Nat.cast_le.mpr (Finset.card_le_card inc)).trans
      (entropy N d _ (Nat.floor_le (mul_nonneg hδ.le (Nat.cast_nonneg N))))
  · have empty : family z T active b e=∅ := by
      ext S
      exact ⟨fun hs => (mem_family.mp hs).2.elim (fun w hw => (non ⟨w,hw.1⟩).elim),by simp⟩
    rw [empty,Finset.card_empty,Nat.cast_zero]
    exact (exp_pos _).le

/-- Deterministic cardinality truncation preserves retained-entry dependence. -/
noncomputable def limited {N : ℕ} (z : Flat N N) (T active : Finset (Fin N)) (b e κ : ℝ) :=
  if ((family z T active b e).card:ℝ) ≤ exp (κ*N) then family z T active b e else ∅

theorem limited_card {N : ℕ} (z : Flat N N) (T active : Finset (Fin N)) (b e κ : ℝ) :
    ((limited z T active b e κ).card:ℝ) ≤ exp (κ*N) := by
  unfold limited
  split_ifs with h
  · exact h
  · simpa using (exp_pos (κ*N)).le

theorem measurable_limited {N : ℕ} (T active : Finset (Fin N)) (b e κ : ℝ) :
    Measurable (fun z : Flat N N => limited z T active b e κ) :=
  (Measurable.of_discrete (f:=fun U : Finset (Finset (Fin N)) =>
    if (U.card:ℝ)≤exp (κ*N) then U else ∅)).comp (measurable_family T active b e)

end GameUniqueness.DeletedFeasibleGeometry
