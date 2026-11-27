import MatrixGames.RowDeletedSupportLabels

/-! Deterministic localization of the support and the row basis at a
vertex. The removed row is used only to check its large-entry exceptions
and the small loss in the opposing optimizer. -/
namespace GameUniqueness.DeletedFeasibleGeometry
open Real Set Finset MeasureTheory ActualDeletion ActualSupport FeasibleShape
open scoped Classical Topology symmDiff

noncomputable def cut {N : ℕ} (i : Fin N) (p : Fin N → ℝ) (l : Fin N) :=
  (p l-(if i=l then p i else 0))/(1-p i)

theorem cut_strategy {N : ℕ} (i : Fin N) {p : Fin N → ℝ} (hp : IsStrategy p) (small : p i<1) :
    IsStrategy (cut i p) := by
  refine ⟨fun j => div_nonneg ?_ (sub_pos.mpr small).le,?_⟩
  · by_cases h : i=j
    · subst j; simp
    · simp [h,hp.1 j]
  · simp [cut,←Finset.sum_div,Finset.sum_sub_distrib,hp.2,(sub_pos.mpr small).ne']

theorem cut_support {N : ℕ} (i : Fin N) {p : Fin N → ℝ} (hp : IsStrategy p) :
    support (cut i p) ⊆ support p ∩ (Finset.univ.erase i) := by
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  have ne : i≠j := by rintro rfl; simp [cut] at h
  have pos : 0<p j := lt_of_le_of_ne (hp.1 j) (fun zero => by simp [cut,ne,←zero] at h)
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,pos⟩,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩

private theorem cut_pay {N : ℕ} (z : Flat N N) (i j : Fin N) (p : Fin N → ℝ) :
    colPay (readBoard z) (cut i p) j =
      (colPay (readBoard z) p j - p i*z (i,j))/(1-p i) := by
  simp only [colPay,cut,readBoard,div_mul_eq_mul_div,←Finset.sum_div,sub_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- With a row deleted, its small coordinate in the opposing optimum
can be removed. Entries of that row above B are allowed in the mask T. -/
theorem cut_feasible {N : ℕ} (hn : 0<N) {z : Flat N N} {v B b : ℝ} (hb : 0≤b)
    {p : Fin N → ℝ} (hp : RowOptimalAt (readBoard z) v p) (i : Fin N) (T : Finset (Fin N))
    (small : p i≤1/2) (val : |v|≤(b/sqrt N)/4) (loss : B*p i≤(b/sqrt N)/4)
    (entries : ∀ j∉T, z (i,j)≤B) : cut i p∈feasible (reflected z) T b := by
  have hi : p i<1 := by linarith
  refine ⟨cut_strategy i hp.1 hi,fun j hj => ?_⟩
  have dual : rowPay (readBoard (reflected z)) (cut i p) j = -(colPay (readBoard z) (cut i p) j) := by
    simp [rowPay,colPay,readBoard,reflected,Finset.sum_neg_distrib,mul_comm]
  rw [dual,cut_pay,←neg_div,div_le_iff₀ (sub_pos.mpr hi)]
  have low := (abs_le.mp val).1
  have a := mul_le_mul_of_nonneg_left (entries j hj) (hp.1.1 i)
  have v' := hp.2 j
  have b' : 0≤b/sqrt N := div_nonneg hb (sqrt_nonneg _)
  nlinarith only [a,low,v',loss,mul_le_mul_of_nonneg_left small b']

/-- J is directly observable in the input label family. The recovered
basis I is contained in a label U with at most D extra indices. -/
theorem basis_labels {N : ℕ} (hn : 0<N) {z : Flat N N} {v B b e : ℝ}
    (hb : 0≤b) {p q : Fin N → ℝ} (hp : RowOptimalAt (readBoard z) v p)
    (hq : ColOptimalAt (readBoard z) v q) (i : Fin N) (T I : Finset (Fin N)) (D : ℕ)
    (basis : I⊆tightRows (readBoard z) v q) (rank : I.card=(support q).card)
    (gap : (tightRows (readBoard z) v q).card ≤ (support q).card+D)
    (cap : (((support q).card+D:ℕ):ℝ) ≤ (1/2+e)*N)
    (small : p i≤1/2) (val : |v|≤(b/sqrt N)/4) (loss : B*p i≤(b/sqrt N)/4)
    (entries : ∀ j∉T, z (i,j)≤B) :
    support q∈family z {i} Finset.univ b e ∧
      ∃ U∈family (reflected z) T (Finset.univ.erase i) b e, I⊆U ∧ (U \ I).card≤D := by
  have qf : q∈feasible z {i} b := by
    refine ⟨hq.1,fun j _ => (hq.2 j).trans ?_⟩
    have vs := (abs_le.mp val).2
    linarith only [vs,div_nonneg hb (sqrt_nonneg (N:ℝ))]
  have qs : ((support q).card:ℝ) ≤ (1/2+e)*N := (Nat.cast_le.mpr (Nat.le_add_right ..)).trans cap
  refine ⟨mem_family.mpr ⟨qs,q,qf,by simp⟩,?_⟩
  let U := I∪support p
  have tu : U ⊆ tightRows (readBoard z) v q :=
    Finset.union_subset basis (complementary_slackness hp hq).1
  have hU := (Finset.card_le_card tu).trans gap
  have iu : I⊆U := Finset.subset_union_left
  have rc := cut_support i hp.1
  refine ⟨U,mem_family.mpr ⟨(Nat.cast_le.mpr hU).trans cap,cut i p,
    cut_feasible hn hb hp i T small val loss entries,?_⟩,iu,?_⟩
  · exact rc.trans (Finset.inter_subset_inter Finset.subset_union_right (Finset.Subset.refl _))
  · rw [Finset.card_sdiff iu,rank]
    omega

end GameUniqueness.DeletedFeasibleGeometry
