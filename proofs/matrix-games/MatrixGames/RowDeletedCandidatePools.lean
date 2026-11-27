import MatrixGames.RowDeletedVertexCandidates

/-! Observable row-deleted candidate pools with a uniform entropy budget. -/
namespace GameUniqueness.DeletedCandidatePool
open MeasureTheory Set Finset Real ActualDeletion ActualSupport FeasibleShape
  DeletedFeasibleGeometry RowDeletionExclusion
open scoped Classical Topology symmDiff

private abbrev Mask (N : ℕ) := Finset (Fin N)
private abbrev Pair (N : ℕ) := BasisMasks (Fin N) (Fin N)
abbrev Data (n : ℕ) := Fin n → Fin (n+1) → ℝ
abbrev Pool (n : ℕ) := Fin (n+1) → Data n → Finset (Pair (n+1))

local instance {α : Type*} : MeasurableSpace (Finset α) := ⊤
local instance {α : Type*} : DiscreteMeasurableSpace (Finset α) := ⟨fun _ => trivial⟩

private noncomputable def raw {N : ℕ} (z : Flat N N) (i : Fin N) (r D : ℕ) (b e : ℝ) :
    Finset (Pair N) :=
  ((maskBall (∅ : Mask N) r).biUnion fun T =>
    (family (reflected z) T (Finset.univ.erase i) b e).biUnion fun U => maskBall U D).product
    (family z {i} Finset.univ b e)

private theorem raw_meas {N : ℕ} (i : Fin N) (r D : ℕ) (b e : ℝ) :
    Measurable (fun z : Flat N N => raw z i r D b e) := by
  have mref : Measurable (@reflected N) := by unfold reflected; fun_prop
  have each (k : Pair N) : MeasurableSet {z : Flat N N | k ∈ raw z i r D b e} := by
    let E (T U : Mask N) := {z : Flat N N | U∈family (reflected z) T (Finset.univ.erase i) b e}
    have eq : {z : Flat N N | k∈raw z i r D b e} =
        (⋃ T∈maskBall (∅ : Mask N) r, ⋃ (U : Mask N) (_ : k.1∈maskBall U D), E T U) ∩
          {z | k.2∈family z {i} Finset.univ b e} := by
      ext z
      simp only [raw,Set.mem_setOf_eq,Finset.mem_product,Finset.mem_biUnion,Set.mem_inter_iff,
        Set.mem_iUnion,E]
      aesop
    rw [eq]
    apply MeasurableSet.inter _ (closed_label {i} Finset.univ k.2 b e).measurableSet
    exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun U =>
      MeasurableSet.iUnion fun _ => (closed_label T (Finset.univ.erase i) U b e).measurableSet.preimage mref
  apply measurable_to_countable'
  intro U
  have eq : (fun z : Flat N N => raw z i r D b e) ⁻¹' {U} =
      ⋂ k, if k∈U then {z | k∈raw z i r D b e} else {z | k∈raw z i r D b e}ᶜ := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
    constructor
    · intro h k
      by_cases hk : k∈U <;> simp [hk,h]
    · intro h
      ext k
      specialize h k
      by_cases hk : k∈U <;> simpa [hk] using h
  rw [eq]
  exact MeasurableSet.iInter fun k => by split_ifs <;> first | exact each k | exact (each k).compl

private noncomputable def fill {n : ℕ} (i : Fin (n+1)) (d : Data n) : Flat (n+1) (n+1) :=
  fun ij => i.insertNth (α:=fun _ => Fin (n+1) → ℝ) 0 d ij.1 ij.2

private theorem fill_meas {n : ℕ} (i : Fin (n+1)) : Measurable (fill i) := by
  apply measurable_pi_lambda; rintro ⟨j,k⟩
  by_cases hj : j=i
  · subst j; simpa [fill,Fin.insertNth_apply_same] using (measurable_const (a:=(0:ℝ)) : Measurable (fun _ : Data n => 0))
  · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [fill,Fin.insertNth_apply_succAbove] using (measurable_pi_apply k).comp (measurable_pi_apply u)

private theorem raw_fill {n : ℕ} (i : Fin (n+1)) (A : Fin (n+1) → Fin (n+1) → ℝ) (r D : ℕ) (b e : ℝ) :
    raw (fill i (omitRow i A)) i r D b e = raw (fun ij => A ij.1 ij.2) i r D b e := by
  let B := fill i (omitRow i A)
  have agree (j : Fin (n+1)) (hj : j≠i) (k : Fin (n+1)) : B (j,k)=A j k := by
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hj
    simp [B,fill,omitRow,Fin.insertNth_apply_succAbove]
  have c := family_congr (z:=B) (z':=fun ij => A ij.1 ij.2) {i} Finset.univ b e
    (fun j hj k _ => agree j (by simpa using hj) k)
  have row (T : Mask (n+1)) := family_congr (z:=reflected B)
    (z':=reflected (fun ij => A ij.1 ij.2)) T (Finset.univ.erase i) b e
    (fun j _ k hk => congrArg Neg.neg (agree k (Finset.mem_erase.mp hk).1 j))
  change raw B i r D b e = _
  simp only [raw,c,row]

private theorem biUnion_card {α β : Type*} [DecidableEq β] (S : Finset α) (F : α → Finset β)
    (u : ℝ) (bd : ∀ i∈S, ((F i).card:ℝ)≤u) : ((S.biUnion F).card:ℝ) ≤ S.card*u := by
  apply (Nat.cast_le.mpr (Finset.card_biUnion_le (s:=S) (t:=F))).trans
  push_cast
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum bd

noncomputable def outliers {N : ℕ} (z : Flat N N) (B : ℝ) (i : Fin N) :=
  Finset.univ.filter (fun j => B<z (i,j))

/-- All assertions required on the original board to retain every support
and every recovered basis in the deleted-data pool. -/
def ready {n : ℕ} (r D : ℕ) (b e η B : ℝ) (z : Flat (n+1) (n+1)) : Prop :=
  z∉badAfter n η b r ∧ reflected z∉badAfter n η b r ∧
    (∀ i, (outliers z B i).card ≤ r) ∧
    ∀ v p q, RowOptimalAt (readBoard z) v p → IsVertex (ColOptimalAt (readBoard z) v) q →
      (tightRows (readBoard z) v q).card ≤ (support q).card+D ∧
      (((support q).card+D:ℕ):ℝ) ≤ (1/2+e)*(n+1:ℕ) ∧ |v| ≤ (b/sqrt (n+1:ℕ))/4 ∧
      ∀ i, p i≤1/2 ∧ B*p i≤(b/sqrt (n+1:ℕ))/4

/-- A board-independent exponential cardinality cap holds at every input
to the pool, even though localization is needed only on ready boards. -/
theorem exists_pool (κ : ℝ) (hk : 0<κ) :
    ∃ e>0, ∃ η>0, ∃ δ>0, ∀ (n r D : ℕ) (b B : ℝ), 0≤b → 1≤r →
      (r:ℝ)≤δ*(n+1:ℕ) → (D:ℝ)≤δ*(n+1:ℕ) →
      ∃ pool : Pool n, (∀ i k, MeasurableSet {d | k∈pool i d}) ∧
        (∀ i d, (pool i d).card ≤ ⌊exp (κ*(n+1:ℕ))⌋₊) ∧
        ∀ (A : Fin (n+1) → Fin (n+1) → ℝ), ready r D b e η B (fun ij => A ij.1 ij.2) →
        ∀ v p q, RowOptimalAt A v p → IsVertex (ColOptimalAt A v) q →
        ∀ I⊆tightRows A v q, I.card=(support q).card → ∀ i, (I,support q)∈pool i (omitRow i A) := by
  let h := κ/4
  have hh : 0<h := by dsimp [h]; positivity
  obtain ⟨e,he,η,hη,fam⟩ := family_budget h hh
  obtain ⟨δ,hδ,ent⟩ := small_entropy h hh
  refine ⟨e,he,η,hη,δ,hδ,?_⟩
  intro n r D b B hb one smallR smallD
  let N := n+1
  let L := ⌊exp (κ*(N:ℝ))⌋₊
  let select := fun K : Finset (Pair N) => if K.card≤L then K else ∅
  let pool : Pool n := fun i d => select (raw (fill i d) i r D b e)
  refine ⟨pool,?_,?_,?_⟩
  · intro i k
    exact (show MeasurableSet {s : Finset (Pair N) | k∈s} from MeasurableSet.of_discrete).preimage
      ((measurable_of_finite select).comp ((raw_meas i r D b e).comp (fill_meas i)))
  · intro i d
    dsimp only [pool,select]
    split_ifs with h
    · exact h
    · simp
  · intro A readyA v p q hp hq I basis rank i
    let z : Flat N N := fun ij => A ij.1 ij.2
    obtain ⟨pr,du,outs,all⟩ := readyA
    obtain ⟨gap,cap,val,tiny⟩ := all v p q hp hq
    let X := exp (h*N)
    let T := outliers z B i
    have mask (U : Mask N) (k : ℕ) (hk' : (k:ℝ)≤δ*N) : ((maskBall U k).card:ℝ)≤X := ent N k U hk'
    have one' : ({i} : Mask N).card≤r := by simpa using one
    have col := fam n r z {i} Finset.univ b hb one' pr
    have row (T' : Mask N) (hT : T'∈maskBall ∅ r) :
        ((family (reflected z) T' (Finset.univ.erase i) b e).card:ℝ) ≤ X :=
      fam n r (reflected z) T' (Finset.univ.erase i) b hb
        (by simpa [symmDiff] using (Finset.mem_filter.mp hT).2) du
    have bound : ((raw z i r D b e).card:ℝ)≤exp (κ*N) := by
      rw [show (raw z i r D b e).card = _ from Finset.card_product _ _,Nat.cast_mul]
      have inner (T' : Mask N) (inT : T'∈maskBall ∅ r) :=
        (biUnion_card (family (reflected z) T' (Finset.univ.erase i) b e) (fun U => maskBall U D) X
          (fun U _ => mask U D smallD)).trans (mul_le_mul_of_nonneg_right (row T' inT) (exp_pos _).le)
      have outer := (biUnion_card (maskBall (∅ : Mask N) r) _ (X*X) inner).trans
        (mul_le_mul_of_nonneg_right (mask ∅ r smallR) (mul_nonneg (exp_pos _).le (exp_pos _).le))
      apply (mul_le_mul outer col (Nat.cast_nonneg _) (by dsimp [X]; positivity)).trans_eq
      dsimp [X,h,N]
      rw [←exp_add,←exp_add,←exp_add]
      congr 1; ring
    have en (j : Fin N) (hj : j∉T) : z (i,j)≤B :=
      le_of_not_gt (fun bad => hj (Finset.mem_filter.mpr ⟨mem_univ _,bad⟩))
    obtain ⟨cq,U,hU,sub,extra⟩ := basis_labels (z:=z) (Nat.succ_pos n) hb hp hq.1 i T I D basis rank gap cap
      (tiny i).1 val (tiny i).2 en
    change (I,support q)∈select (raw (fill i (omitRow i A)) i r D b e)
    rw [raw_fill]
    change (I,support q)∈select (raw z i r D b e)
    rw [show select (raw z i r D b e)=raw z i r D b e from if_pos (Nat.le_floor bound)]
    apply Finset.mem_product.mpr ⟨?_,cq⟩
    refine Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa [symmDiff] using outs i
    · refine Finset.mem_biUnion.mpr ⟨U,hU,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simpa [symmDiff,Finset.sdiff_eq_empty_iff_subset.mpr sub] using extra

end GameUniqueness.DeletedCandidatePool
