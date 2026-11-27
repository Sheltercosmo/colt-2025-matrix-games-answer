import MatrixGames.SaddleUniquenessGeometry
import Mathlib.Topology.Sets.Opens

/-! Many binding constraints survive entrywise limits. Passing to a vertex of
the exposed optimal face preserves all prescribed payoff equalities. -/
namespace GameUniqueness.TightFace
open Set

abbrev Flat (n : ℕ) := Fin n × Fin n → ℝ

def witness (n k : ℕ) : Set (Flat n) :=
  {b | ∃ v p q, RowOptimalAt (fun i j => b (i,j)) v p ∧
    ColOptimalAt (fun i j => b (i,j)) v q ∧
    k ≤ (tightRows (fun i j => b (i,j)) v q).card ∧
    k ≤ (tightCols (fun i j => b (i,j)) v p).card}

theorem mem_of_supports {n k : ℕ} {b : Flat n} {v p q}
    (hp : RowOptimalAt (fun i j => b (i,j)) v p)
    (hq : ColOptimalAt (fun i j => b (i,j)) v q)
    (hpk : k ≤ (support p).card) (hqk : k ≤ (support q).card) : b ∈ witness n k :=
  ⟨v,p,q,hp,hq,hpk.trans (Finset.card_le_card (complementary_slackness hp hq).1),
    hqk.trans (Finset.card_le_card (complementary_slackness hp hq).2)⟩

private abbrev Pair (n : ℕ) := stdSimplex ℝ (Fin n) × stdSimplex ℝ (Fin n)
private abbrev Z (n : ℕ) := Flat n × Pair n
private def r {n : ℕ} (i : Fin n) (z : Z n) := rowPay (fun a b => z.1 (a,b)) z.2.2.val i
private def c {n : ℕ} (j : Fin n) (z : Z n) := colPay (fun a b => z.1 (a,b)) z.2.1.val j
private def w {n : ℕ} (z : Z n) := ∑ i, z.2.1.val i * r i z
private theorem cr {n : ℕ} (i : Fin n) : Continuous (r i) := by
  unfold r rowPay
  exact continuous_finset_sum _ fun j _ => ((continuous_apply (i,j)).comp continuous_fst).mul
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd.snd))
private theorem cc {n : ℕ} (j : Fin n) : Continuous (c j) := by
  unfold c colPay
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd.fst)).mul
    ((continuous_apply (i,j)).comp continuous_fst)
private theorem cw (n : ℕ) : Continuous (w (n:=n)) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd.fst)).mul (cr i)

private def level {n : ℕ} (I J : Finset (Fin n)) : Set (Z n) :=
  (⋂ i, {z | r i z ≤ w z}) ∩ (⋂ j, {z | w z ≤ c j z}) ∩
  (⋂ i ∈ I, {z | r i z = w z}) ∩ (⋂ j ∈ J, {z | c j z = w z})

private theorem closed_level {n : ℕ} (I J : Finset (Fin n)) : IsClosed (level I J) :=
  (((isClosed_iInter fun i => isClosed_le (cr i) (cw n)).inter
    (isClosed_iInter fun j => isClosed_le (cw n) (cc j))).inter
    (isClosed_biInter fun i _ => isClosed_eq (cr i) (cw n))).inter
    (isClosed_biInter fun j _ => isClosed_eq (cc j) (cw n))

private theorem weighted_pay_eq {n : ℕ} {A : Fin n → Fin n → ℝ} {v p q}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) :
    ∑ i, p i * rowPay A q i = v := by
  apply le_antisymm
  · calc
      _ ≤ ∑ i, p i * v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq.2 i) (hp.1.1 i)
      _ = v := by rw [← Finset.sum_mul,hp.1.2,one_mul]
  · rw [expectedPay_comm]
    calc
      v = ∑ j, v * q j := by rw [← Finset.mul_sum,hq.1.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hp.2 j) (hq.1.1 j)

theorem closed_witness (n k : ℕ) : IsClosed (witness n k) := by
  classical
  let L := {I : Finset (Fin n) // k ≤ I.card}
  have eqn : witness n k = ⋃ (I : L) (J : L), Prod.fst '' level I.val J.val := by
    ext b
    simp only [mem_iUnion]
    constructor
    · rintro ⟨v,p,q,hp,hq,hi,hj⟩
      let z : Z n := (b,⟨p,hp.1⟩,⟨q,hq.1⟩)
      have h : w z = v := weighted_pay_eq hp hq
      refine ⟨⟨_,hi⟩,⟨_,hj⟩,z,?_,rfl⟩
      simp only [level,mem_inter_iff,mem_iInter,mem_setOf_eq,h]
      exact ⟨⟨⟨hq.2,hp.2⟩,fun i hi => (Finset.mem_filter.mp hi).2⟩,
        fun j hj => (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨I,J,z,hz,rfl⟩
      simp only [level,mem_inter_iff,mem_iInter,mem_setOf_eq] at hz
      refine ⟨w z,z.2.1.val,z.2.2.val,⟨z.2.1.property,hz.1.1.2⟩,
        ⟨z.2.2.property,hz.1.1.1⟩,I.property.trans (Finset.card_le_card ?_),
        J.property.trans (Finset.card_le_card ?_)⟩
      · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.1.2 i hi⟩
      · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.2 j hj⟩
  rw [eqn]
  exact isClosed_iUnion_of_finite fun I => isClosed_iUnion_of_finite fun J =>
    isClosedMap_fst_of_compactSpace _ (closed_level I.val J.val)

theorem col_vertex_of_face {n : ℕ} {A : Fin n → Fin n → ℝ} {v q} (hq : ColOptimalAt A v q) :
    ∃ z, IsVertex (ColOptimalAt A v) z ∧ tightRows A v q ⊆ tightRows A v z ∧ support z ⊆ support q := by
  classical
  let I := tightRows A v q
  let F := fun z => ColOptimalAt A v z ∧ (∀ i ∈ I, rowPay A z i = v) ∧ ∀ j, q j = 0 → z j = 0
  have rc (i : Fin n) : Continuous (fun z => rowPay A z i) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  have kc : IsCompact {z | ColOptimalAt A v z} := by
    have hc : IsClosed (⋂ i : Fin n, {z | rowPay A z i ≤ v}) :=
      isClosed_iInter fun i => isClosed_le (rc i) continuous_const
    convert (isCompact_stdSimplex (Fin n)).inter_right hc using 1
    ext z
    simp [ColOptimalAt,IsStrategy,stdSimplex]
  have kf : IsCompact (setOf F) := by
    have hc : IsClosed (⋂ i ∈ I, {z | rowPay A z i = v}) :=
      isClosed_biInter fun i _ => isClosed_eq (rc i) continuous_const
    have hs : IsClosed (⋂ j, ⋂ (_ : q j = 0), {z : Fin n → ℝ | z j = 0}) :=
      isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply j) continuous_const
    convert kc.inter_right (hc.inter hs) using 1
    ext z
    simp [F]
  have hf : F q := ⟨hq,(fun i hi => (Finset.mem_filter.mp hi).2),fun _ h => h⟩
  obtain ⟨z,hz⟩ := kf.extremePoints_nonempty ⟨q,hf⟩
  have he := vertex_of_extreme hz
  refine ⟨z,⟨he.1.1,?_⟩,(fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.1.2.1 i hi⟩),?_⟩
  rotate_left
  · intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,lt_of_le_of_ne (hq.1.1 j) (fun h => ?_)⟩
    exact ((Finset.mem_filter.mp hj).2 : 0 < z j).ne' (he.1.2.2 j h.symm)
  intro y t hy ht hy'
  have eqy (i) (hi : i ∈ I) : rowPay A y i = v := by
    have h := hy'.2 i
    rw [rowPay_extension,he.1.2.1 i hi] at h
    have hh := hy.2 i
    nlinarith
  have zero (j) (hj : q j = 0) : y j = 0 := by
    have h := hy'.1.1 j
    change 0 ≤ z j+t*(z j-y j) at h
    rw [he.1.2.2 j hj] at h
    have h' := hy.1.1 j
    nlinarith
  exact he.2 y t ⟨hy,eqy,zero⟩ ht ⟨hy',(fun i hi => by
    rw [rowPay_extension,he.1.2.1 i hi,eqy i hi]; ring),fun j hj => by
    change z j+t*(z j-y j)=0
    rw [he.1.2.2 j hj,zero j hj]; ring⟩

theorem col_vertex_preserving {n : ℕ} {A : Fin n → Fin n → ℝ} {v q} (hq : ColOptimalAt A v q) :
    ∃ z, IsVertex (ColOptimalAt A v) z ∧ tightRows A v q ⊆ tightRows A v z := by
  obtain ⟨z,hv,ht,_⟩ := col_vertex_of_face hq
  exact ⟨z,hv,ht⟩

theorem row_vertex_preserving {n : ℕ} {A : Fin n → Fin n → ℝ} {v p} (hp : RowOptimalAt A v p) :
    ∃ z, IsVertex (RowOptimalAt A v) z ∧ tightCols A v p ⊆ tightCols A v z := by
  simpa only [IsVertex,colOptimalAt_dual,tightRows_dual] using
    col_vertex_preserving ((colOptimalAt_dual A v p).mpr hp)

end GameUniqueness.TightFace
