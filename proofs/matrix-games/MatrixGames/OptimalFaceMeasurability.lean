import MatrixGames.FiniteMatrixMinimax
import MatrixGames.AtomicNonuniquenessWitnesses
import MatrixGames.VertexCertificateProbability
import Mathlib.Topology.Sets.Opens

/-! The event that a finite game fails to have a unique pair of optimal
strategies is a countable union of closed sets in the entries of the board. -/
namespace GameUniqueness
open Set MeasureTheory
open scoped BigOperators

private abbrev Board (n : ℕ) := Fin n × Fin n → ℝ
private abbrev Pair (n : ℕ) := (stdSimplex ℝ (Fin n)) × (stdSimplex ℝ (Fin n))

private def compatible {n : ℕ} (b : Board n) (s : Pair n) : Prop :=
  ∀ i j, rowPay (fun i j => b (i,j)) s.2.val i ≤ colPay (fun i j => b (i,j)) s.1.val j

private theorem compatible_iff {n : ℕ} [Nonempty (Fin n)] (b : Board n) (s : Pair n) :
    compatible b s ↔ ∃ v, RowOptimalAt (fun i j => b (i,j)) v s.1.val ∧
      ColOptimalAt (fun i j => b (i,j)) v s.2.val := by
  constructor
  · intro h
    let A := fun i j => b (i,j)
    let w := rowPay A s.2.val
    exact ⟨Finset.univ.sup' Finset.univ_nonempty w,
      ⟨s.1.property,fun j => Finset.sup'_le _ _ (fun i _ => h i j)⟩,
      ⟨s.2.property,fun i => Finset.le_sup' _ (Finset.mem_univ i)⟩⟩
  · rintro ⟨v,hp,hq⟩ i j
    exact (hq.2 i).trans (hp.2 j)

private theorem bad_iff_two_pairs {n : ℕ} [Nonempty (Fin n)] (b : Board n) :
    b ∈ badBoards n ↔ ∃ s t, compatible b s ∧ compatible b t ∧ s ≠ t := by
  let A := fun i j => b (i,j)
  obtain ⟨v,p,q,hp,hq⟩ := exists_saddle A
  let s : Pair n := (⟨p,hp.1⟩,⟨q,hq.1⟩)
  have hs : compatible b s := (compatible_iff b s).mpr ⟨v,hp,hq⟩
  constructor
  · intro hbad
    by_contra h
    have hu (z : Pair n) (hz : compatible b z) : z = s :=
      Classical.byContradiction fun ne => h ⟨z,s,hz,hs,ne⟩
    apply hbad
    refine ⟨v,⟨p,hp,?_⟩,⟨q,hq,?_⟩⟩
    · intro p' hp'
      let z : Pair n := (⟨p',hp'.1⟩,⟨q,hq.1⟩)
      exact congrArg (fun u : Pair n => u.1.val) (hu z ((compatible_iff b z).mpr ⟨v,hp',hq⟩))
    · intro q' hq'
      let z : Pair n := (⟨p,hp.1⟩,⟨q',hq'.1⟩)
      exact congrArg (fun u : Pair n => u.2.val) (hu z ((compatible_iff b z).mpr ⟨v,hp,hq'⟩))
  · rintro ⟨s,t,hs,ht,hne⟩ ⟨u,⟨p',hp',hpu⟩,⟨q',hq',hqu⟩⟩
    obtain ⟨v₁,hs₁,hs₂⟩ := (compatible_iff b s).mp hs
    obtain ⟨v₂,ht₁,ht₂⟩ := (compatible_iff b t).mp ht
    obtain rfl := saddle_value_unique hp' hq' hs₁ hs₂
    obtain rfl := saddle_value_unique hs₁ hs₂ ht₁ ht₂
    exact hne (Prod.ext (Subtype.ext ((hpu _ hs₁).trans (hpu _ ht₁).symm))
      (Subtype.ext ((hqu _ hs₂).trans (hqu _ ht₂).symm)))

private theorem closed_compatible (n : ℕ) :
    IsClosed {z : Board n × Pair n | compatible z.1 z.2} := by
  have he : {z : Board n × Pair n | compatible z.1 z.2} =
      ⋂ i, ⋂ j, {z : Board n × Pair n | rowPay (fun i j => z.1 (i,j)) z.2.2.val i ≤
        colPay (fun i j => z.1 (i,j)) z.2.1.val j} := by
    ext z
    simp [compatible]
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_le
  · exact continuous_finset_sum _ fun k _ => ((continuous_apply (i,k)).comp continuous_fst).mul
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd.snd))
  · exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd.fst)).mul
      ((continuous_apply (k,j)).comp continuous_fst)

/-- A closed level set in board space: at least two saddle pairs are a
prescribed positive distance apart. The projection has a compact fiber. -/
private def separatedPairSet (n k : ℕ) : Set (Board n) :=
  Prod.fst '' {z : Board n × (Pair n × Pair n) | compatible z.1 z.2.1 ∧
    compatible z.1 z.2.2 ∧ 1/((k:ℝ)+1) ≤ dist z.2.1 z.2.2}

private theorem closed_separatedPairSet (n k : ℕ) : IsClosed (separatedPairSet n k) := by
  apply isClosedMap_fst_of_compactSpace
  have h₁ : IsClosed {z : Board n × (Pair n × Pair n) | compatible z.1 z.2.1} :=
    (closed_compatible n).preimage (continuous_fst.prodMk continuous_snd.fst)
  have h₂ : IsClosed {z : Board n × (Pair n × Pair n) | compatible z.1 z.2.2} :=
    (closed_compatible n).preimage (continuous_fst.prodMk continuous_snd.snd)
  exact h₁.inter (h₂.inter (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)))

/-- The genuine nonuniqueness event is Borel and in fact F-sigma. -/
theorem badBoards_eq_iUnion_closed (n : ℕ) :
    ∃ K : ℕ → Set (Board n), (∀ k, IsClosed (K k)) ∧ badBoards n = ⋃ k, K k := by
  cases n with
  | zero =>
    refine ⟨fun _ => Set.univ,fun _ => isClosed_univ,?_⟩
    ext b
    simp only [iUnion_const, mem_univ, iff_true]
    rintro ⟨v,⟨p,hp,_⟩,_⟩
    have := hp.1.2
    simp at this
  | succ n =>
    refine ⟨separatedPairSet (n+1),closed_separatedPairSet _,?_⟩
    ext b
    rw [bad_iff_two_pairs]
    constructor
    · rintro ⟨s,t,hs,ht,ne⟩
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
      exact Set.mem_iUnion.mpr ⟨k,⟨(b,s,t),⟨hs,ht,hk.le⟩,rfl⟩⟩
    · intro h
      obtain ⟨k,⟨b,s,t⟩,⟨hs,ht,hd⟩,rfl⟩ := Set.mem_iUnion.mp h
      refine ⟨s,t,hs,ht,dist_pos.mp (lt_of_lt_of_le ?_ hd)⟩
      positivity

theorem measurableSet_badBoards (n : ℕ) : MeasurableSet (badBoards n) := by
  obtain ⟨K,hK,h⟩ := badBoards_eq_iUnion_closed n
  rw [h]
  exact MeasurableSet.iUnion fun k => (hK k).measurableSet

private def maskAt {n : ℕ} (I : Finset (Fin n)) (k : ℕ) (w : Fin n → ℝ) : Prop :=
  (∀ j ∈ I, 1/(k+1:ℝ) ≤ w j) ∧ ∀ j ∉ I, w j = 0

private theorem support_of_mask {n k : ℕ} {I : Finset (Fin n)} {w : Fin n → ℝ}
    (h : maskAt I k w) : support w = I := by
  ext j
  constructor
  · intro hj
    by_contra hj'
    exact ((Finset.mem_filter.mp hj).2 : 0 < w j).ne' (h.2 j hj')
  · intro hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (by positivity) (h.1 j hj)⟩

private theorem support_radius {n : ℕ} [Nonempty (Fin n)] (w : Fin n → ℝ) :
    ∃ r > 0, ∀ j ∈ support w, r ≤ w j := by
  classical
  let f := fun j => if 0 < w j then w j else 1
  refine ⟨Finset.univ.inf' Finset.univ_nonempty f,(Finset.lt_inf'_iff _).mpr ?_,?_⟩
  · intro j _
    dsimp [f]
    split_ifs with h <;> first | assumption | norm_num
  · intro j hj
    have hp := (Finset.mem_filter.mp hj).2
    simpa [f,hp] using Finset.inf'_le f (Finset.mem_univ j)

private def matchedLevel (n k : ℕ) (I J : Finset (Fin n)) : Set (Board n) :=
  Prod.fst '' {z : Board n × Pair n | compatible z.1 z.2 ∧
    maskAt I k z.2.1.val ∧ maskAt J k z.2.2.val}

private theorem closed_mask {X : Type*} [TopologicalSpace X] {n : ℕ}
    (I : Finset (Fin n)) (k : ℕ) (f : X → Fin n → ℝ)
    (hf : ∀ i, Continuous (fun x => f x i)) : IsClosed {x | maskAt I k (f x)} := by
  have he : {x | maskAt I k (f x)} =
      (⋂ j ∈ I, {x | 1/(k+1:ℝ) ≤ f x j}) ∩ (⋂ j ∉ I, {x | f x j = 0}) := by
    ext x
    simp [maskAt]
  rw [he]
  exact (isClosed_biInter fun j _ => isClosed_le continuous_const (hf j)).inter
    (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hf j) continuous_const)

private theorem closed_matchedLevel (n k : ℕ) (I J : Finset (Fin n)) :
    IsClosed (matchedLevel n k I J) := by
  apply isClosedMap_fst_of_compactSpace
  exact (closed_compatible n).inter ((closed_mask I k _ (fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd.fst))).inter
    (closed_mask J k _ (fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd.snd))))

private def matched (n : ℕ) (P : ℕ → ℕ → Prop) : Set (Board n) :=
  {b | ∃ s : Pair n, compatible b s ∧ P (support s.1.val).card (support s.2.val).card}

private theorem measurable_matched (n : ℕ) [Nonempty (Fin n)] (P : ℕ → ℕ → Prop) :
    MeasurableSet (matched n P) := by
  classical
  have he : matched n P = ⋃ (I : Finset (Fin n)) (J : Finset (Fin n)) (k : ℕ),
      if P I.card J.card then matchedLevel n k I J else ∅ := by
    ext b
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s,hs,hc⟩
      obtain ⟨r₁,h₁,H₁⟩ := support_radius s.1.val
      obtain ⟨r₂,h₂,H₂⟩ := support_radius s.2.val
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_min h₁ h₂)
      refine ⟨support s.1.val,support s.2.val,k,?_⟩
      rw [if_pos hc]
      refine ⟨(b,s),⟨hs,⟨fun j hj => hk.le.trans ((min_le_left _ _).trans (H₁ j hj)),?_⟩,
        ⟨fun j hj => hk.le.trans ((min_le_right _ _).trans (H₂ j hj)),?_⟩⟩,rfl⟩
      · intro j hj
        exact le_antisymm (le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
          (s.1.property.1 j)
      · intro j hj
        exact le_antisymm (le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
          (s.2.property.1 j)
    · rintro ⟨I,J,k,h⟩
      split_ifs at h with hc
      · obtain ⟨⟨b,s⟩,⟨hs,hi,hj⟩,rfl⟩ := h
        exact ⟨s,hs,by simpa [support_of_mask hi,support_of_mask hj] using hc⟩
      · exact h.elim
  rw [he]
  refine MeasurableSet.iUnion fun I => MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun k => ?_
  split_ifs
  · exact (closed_matchedLevel n k I J).measurableSet
  · exact MeasurableSet.empty

/-- Existence of an equilibrium satisfying any predicate on the two integer
support sizes is a Borel event, including on boards with entire optimal faces. -/
theorem measurableSet_exists_support_pair (n : ℕ) [Nonempty (Fin n)] (P : ℕ → ℕ → Prop) :
    MeasurableSet {b : Fin n × Fin n → ℝ | ∃ v p q,
      RowOptimalAt (fun i j => b (i,j)) v p ∧ ColOptimalAt (fun i j => b (i,j)) v q ∧
      P (support p).card (support q).card} := by
  convert measurable_matched n P using 1
  ext b
  constructor
  · rintro ⟨v,p,q,hp,hq,h⟩
    let s : Pair n := (⟨p,hp.1⟩,⟨q,hq.1⟩)
    exact ⟨s,(compatible_iff b s).mpr ⟨v,hp,hq⟩,h⟩
  · rintro ⟨s,hs,h⟩
    obtain ⟨v,hp,hq⟩ := (compatible_iff b s).mp hs
    exact ⟨v,_,_,hp,hq,h⟩

theorem measurableSet_badSupportBoards (n : ℕ) : MeasurableSet (badSupportBoards n) := by
  cases n with
  | zero =>
    have he : badSupportBoards 0 = Set.univ := by
      ext b
      simp only [mem_univ,iff_true]
      rintro ⟨v,_,p,_,hp,_,_⟩
      have := hp.1.2
      simp at this
    rw [he]
    exact MeasurableSet.univ
  | succ n =>
    have he : badSupportBoards (n+1) = badBoards (n+1) ∪ (matched (n+1) Eq)ᶜ := by
      ext b
      constructor
      · intro h
        by_cases hb : b ∈ badBoards (n+1)
        · exact Or.inl hb
        apply Or.inr
        rintro ⟨s,hs,heq⟩
        obtain ⟨v,hp,hq⟩ := (compatible_iff b s).mp hs
        obtain ⟨w,hw⟩ := Classical.not_not.mp hb
        obtain ⟨p,hp',_⟩ := hw.1
        obtain ⟨q,hq',_⟩ := hw.2
        obtain rfl := saddle_value_unique hp' hq' hp hq
        exact h ⟨w,hw,s.1.val,s.2.val,hp,hq,heq⟩
      · rintro (h|h) ⟨v,hu,p,q,hp,hq,heq⟩
        · exact h ⟨v,hu⟩
        · let s : Pair (n+1) := (⟨p,hp.1⟩,⟨q,hq.1⟩)
          exact h ⟨s,(compatible_iff b s).mpr ⟨v,hp,hq⟩,heq⟩
    rw [he]
    exact (measurableSet_badBoards _).union (measurable_matched _ Eq).compl

end GameUniqueness
