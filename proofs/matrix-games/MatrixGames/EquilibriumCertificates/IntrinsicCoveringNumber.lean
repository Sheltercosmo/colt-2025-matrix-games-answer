import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Finite nets in the intrinsic dimension

The estimate is independent of the shape of the norm ball, the ambient
dimension of an embedding, and the conditioning of any particular basis.
-/
namespace GameUniqueness.EquilibriumCertificates.IntrinsicCover
open Set Metric MeasureTheory Module
open scoped ENNReal BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An internal net for any subset of a ball in a finite-dimensional normed space. -/
theorem bounded_net (S : Set V) (z : V) {R e : ℝ} (hr : 0≤R) (he : 0<e)
    (bounded : ∀ x∈S, dist x z ≤ R) :
    ∃ F : Finset V, (↑F:Set V) ⊆ S ∧ (F.card:ℝ) ≤ (1+3*R/e)^(finrank ℝ V) ∧
      ∀ x∈S, ∃ y∈F, dist x y≤e := by
  classical
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  let k := finrank ℝ V
  let r := e/3
  have rp : 0<r := by dsimp [r]; positivity
  have vpos : 0<μ.real (ball (0:V) 1) := ENNReal.toReal_pos
    (ne_of_gt (measure_ball_pos μ _ (by norm_num))) measure_ball_lt_top.ne
  let sep (F : Finset V) := (↑F : Set V).Pairwise (fun x y => e<dist x y)
  have card (F : Finset V) (ss : (↑F:Set V) ⊆ S) (separated : sep F) :
      (F.card:ℝ) ≤ (1+3*R/e)^k := by
    let f := fun x : V => closedBall x r
    have dis : PairwiseDisjoint (↑F:Set V) f := by
      intro x hx y hy hxy
      apply Set.disjoint_left.mpr
      intro a ha hb
      have a1 := mem_closedBall.mp ha
      have a2 := mem_closedBall.mp hb
      rw [dist_comm a x] at a1
      have s := separated hx hy hxy
      dsimp [r] at a1 a2
      linarith [dist_triangle x a y]
    have incl : (⋃ x∈F, f x) ⊆ closedBall z (R+r) := by
      intro t ht
      obtain ⟨x,memb⟩ := Set.mem_iUnion.mp ht
      obtain ⟨hx,htx⟩ := Set.mem_iUnion.mp memb
      exact mem_closedBall.mpr ((dist_triangle t x z).trans (by linarith [bounded x (ss hx),mem_closedBall.mp htx]))
    have ub := measureReal_mono (μ:=μ) incl measure_closedBall_lt_top.ne
    rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_closedBall)
      (fun _ _ => measure_closedBall_lt_top.ne)] at ub
    simp only [f,Measure.addHaar_real_closedBall μ _ rp.le,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Measure.addHaar_real_closedBall μ _ (add_nonneg hr rp.le)] at ub
    change (F.card:ℝ)*(r^k*μ.real (ball (0:V) 1))≤(R+r)^k*μ.real (ball (0:V) 1) at ub
    rw [←mul_assoc] at ub
    have eq : 1+3*R/e=(R+r)/r := by dsimp [r]; field_simp; ring
    rw [eq,div_pow,le_div_iff₀ (pow_pos rp k)]
    exact le_of_mul_le_mul_right ub vpos
  let K := ⌈(1+3*R/e)^k⌉₊
  let possible := fun j : ℕ => ∃ F : Finset V, (↑F:Set V) ⊆ S ∧ sep F ∧ F.card=j
  have zero : possible 0 := ⟨∅,by simp,by simp [sep],rfl⟩
  obtain ⟨F,ss,separated,hF⟩ := Nat.findGreatest_spec (P:=possible) (Nat.zero_le K) zero
  refine ⟨F,ss,card F ss separated,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro no
  have h (y : V) (hy : y∈F) : e<dist x y := lt_of_not_ge (fun t => no ⟨y,hy,t⟩)
  have fresh : x∉F := fun hf => (not_lt_of_ge he.le) (by simpa using h x hf)
  have ss' : (↑(insert x F) : Set V) ⊆ S := by simpa [Set.insert_subset_iff,hx] using ss
  have sep' : sep (insert x F) := by
    change (↑(insert x F):Set V).Pairwise _
    rw [Finset.coe_insert,Set.pairwise_insert]
    exact ⟨separated,fun y hy _ => ⟨h y hy,by rw [dist_comm]; exact h y hy⟩⟩
  have cap := (card (insert x F) ss' sep').trans (Nat.le_ceil _)
  have c : (insert x F).card ≤ K := by exact_mod_cast cap
  have opt := Nat.le_findGreatest (P:=possible) c ⟨insert x F,ss',sep',rfl⟩
  rw [←hF,Finset.card_insert_of_not_mem fresh] at opt
  omega


omit [FiniteDimensional ℝ V] in
/-- The image of a strategy face can be covered using its affine dimension,
even for arbitrarily ill-conditioned payoff features. -/
theorem simplex_feature_net {I : Type*} [Fintype I] (M : I → V) (S : Finset I)
    (F : Set (I→ℝ)) {R e : ℝ} (hr : 0≤R) (he : 0<e)
    (supported : ∀ q∈F, (∑ i, q i)=1 ∧ ∀ i∉S, q i=0)
    (diameter : ∀ q∈F, ∀ q'∈F, dist (∑ i, q i • M i) (∑ i, q' i • M i)≤R) :
    ∃ G : Finset (I→ℝ), (↑G:Set (I→ℝ)) ⊆ F ∧ (G.card:ℝ)≤(1+3*R/e)^(S.card-1) ∧
      ∀ q∈F, ∃ q'∈G, dist (∑ i, q i • M i) (∑ i, q' i • M i)≤e := by
  classical
  by_cases empty : F=∅
  · subst F; exact ⟨∅,by simp,by simp; positivity,by simp⟩
  obtain ⟨q₀,h₀⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have sn : S.Nonempty := by
    by_contra! no
    have zer : ∀ i,q₀ i=0 := fun i => (supported q₀ h₀).2 i (fun h => no ⟨i,h⟩)
    have := (supported q₀ h₀).1
    simp [zer] at this
  obtain ⟨a,ha⟩ := sn
  let f := fun q : I→ℝ => ∑ i, q i • M i
  let T := (S.erase a).image fun i => M i-M a
  let U := Submodule.span ℝ (↑T:Set V)
  have dim : finrank ℝ U ≤ S.card-1 :=
    (finrank_span_finset_le_card (R:=ℝ) T).trans
      (Finset.card_image_le.trans_eq (Finset.card_erase_of_mem ha))
  have mem (q : F) : f q.val-M a ∈ U := by
    have sum := (supported q.val q.property).1
    have ident : (∑ i, q.val i • (M i-M a)) = f q.val-M a := by
      simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,sum,one_smul,f]
    rw [←ident]
    apply Submodule.sum_mem
    intro i _
    by_cases inside : i∈S.erase a
    · exact U.smul_mem _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i,inside,rfl⟩))
    · by_cases eq : i=a
      · simp [eq]
      · have z := (supported q.val q.property).2 i (fun hi => inside (Finset.mem_erase.mpr ⟨eq,hi⟩))
        simp [z]
  let t (q : F) : U := ⟨f q.val-M a,mem q⟩
  have eqdist (x y : F) : dist (t x) (t y)=dist (f x.val) (f y.val) := by
    change dist (_-M a) (_-M a)=_; simp
  obtain ⟨G,gsub,gcard,gnet⟩ := bounded_net (Set.range t) (t ⟨q₀,h₀⟩) hr he <| by
    rintro _ ⟨q,rfl⟩; rw [eqdist]; exact diameter _ q.property _ h₀
  let lift (x : G) := (gsub x.property).choose
  have repr (x : G) : t (lift x) = x.val := (gsub x.property).choose_spec
  refine ⟨G.attach.image (fun x => (lift x).val),?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy; exact (lift x).property
  · have count := Finset.card_image_le (s:=G.attach) (f:=fun x => (lift x).val)
    rw [Finset.card_attach] at count
    exact (Nat.cast_le.mpr count).trans (gcard.trans (pow_le_pow_right₀ (by linarith [show 0≤3*R/e by positivity]) dim))
  · intro q hq
    obtain ⟨x,hx,near⟩ := gnet (t ⟨q,hq⟩) ⟨_,rfl⟩
    refine ⟨_,Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,?_⟩
    change dist (f q) (f (lift ⟨x,hx⟩).val)≤e
    rw [←eqdist ⟨q,hq⟩ (lift ⟨x,hx⟩),repr]
    exact near

end
end GameUniqueness.EquilibriumCertificates.IntrinsicCover

