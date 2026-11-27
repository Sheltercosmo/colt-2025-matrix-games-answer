import MatrixGames.AtomicSmallSupportWitness

/-! Stability of the finite saddle selector and of its actual positive
supports under arbitrary entrywise perturbations at a strict unique saddle. -/
namespace GameUniqueness.PoissonBridge
open Set Filter MeasureTheory Selector ActualSupport ActualDeletion
open scoped BigOperators Topology

variable {n : ℕ} [Nonempty (Fin n)]

private noncomputable def saddlePair (b : Flat n n) : Pair n :=
  (⟨p (readBoard b),(optimal _).1.1⟩,⟨q (readBoard b),(optimal _).2.1⟩)

private theorem pair_mem (b : Flat n n) : compatible (b,saddlePair b) := fun i j =>
  ((optimal (readBoard b)).2.2 i).trans ((optimal _).1.2 j)

private theorem unique_fiber {b : Flat n n} (hu : BothUniqueAt (readBoard b) (v (readBoard b)))
    (z : Pair n) (hc : compatible (b,z)) : z = saddlePair b := by
  classical
  let val := Finset.univ.sup' Finset.univ_nonempty (rowPay (readBoard b) z.2.val)
  have hp : RowOptimalAt (readBoard b) val z.1.val :=
    ⟨z.1.property,fun j => Finset.sup'_le _ _ (fun i _ => hc i j)⟩
  have hq : ColOptimalAt (readBoard b) val z.2.val :=
    ⟨z.2.property,fun i => Finset.le_sup' _ (Finset.mem_univ i)⟩
  have eq := saddle_value_unique hp hq (optimal _).1 (optimal _).2
  rw [eq] at hp hq
  exact Prod.ext (Subtype.ext (hu.1.unique hp (optimal _).1))
    (Subtype.ext (hu.2.unique hq (optimal _).2))

private theorem saddlePair_continuousAt {b : Flat n n}
    (hu : BothUniqueAt (readBoard b) (v (readBoard b))) : ContinuousAt saddlePair b := by
  apply tendsto_nhds.mpr
  intro U ho hx
  let bad : Set (Z n) := {z | compatible z} ∩ Prod.snd ⁻¹' Uᶜ
  have closed : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace _ ((closed_compatible n).inter (ho.isClosed_compl.preimage continuous_snd))
  have good : b ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨y,z⟩,⟨hc,hn⟩,rfl⟩
    exact hn ((unique_fiber hu z hc).symm ▸ hx)
  filter_upwards [closed.isOpen_compl.mem_nhds good] with c h
  by_contra hn
  exact h ⟨(c,saddlePair c),⟨pair_mem c,hn⟩,rfl⟩

/-- Every optimal selector converges to the unique limiting saddle. -/
theorem selector_tendsto {b : Flat n n} {B : ℕ → Flat n n}
    (hu : BothUniqueAt (readBoard b) (v (readBoard b))) (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun k => p (readBoard (B k))) atTop (𝓝 (p (readBoard b))) ∧
    Tendsto (fun k => q (readBoard (B k))) atTop (𝓝 (q (readBoard b))) ∧
    Tendsto (fun k => v (readBoard (B k))) atTop (𝓝 (v (readBoard b))) := by
  have sc := (saddlePair_continuousAt hu).tendsto.comp hB
  have hp : Tendsto (fun k => p (readBoard (B k))) atTop (𝓝 (p (readBoard b))) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp sc
  have hq : Tendsto (fun k => q (readBoard (B k))) atTop (𝓝 (q (readBoard b))) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp sc
  refine ⟨hp,hq,?_⟩
  have opt := optimal (readBoard b)
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (opt.1.1.2.trans_ne one_ne_zero)
  have pos := lt_of_le_of_ne (opt.1.1.1 i) hi.symm
  have him : i ∈ support (p (readBoard b)) := Finset.mem_filter.mpr ⟨by simp,pos⟩
  have val := (Finset.mem_filter.mp ((complementary_slackness opt.1 opt.2).1 him)).2
  have pay : Tendsto (fun k => rowPay (readBoard (B k)) (q (readBoard (B k))) i) atTop
      (𝓝 (rowPay (readBoard b) (q (readBoard b)) i)) :=
    tendsto_finset_sum _ fun j _ => ((tendsto_pi_nhds.mp hB) (i,j)).mul ((tendsto_pi_nhds.mp hq) j)
  rw [val] at pay
  apply pay.congr'
  filter_upwards [((tendsto_pi_nhds.mp hp) i).eventually (lt_mem_nhds pos)] with k hk
  exact (Finset.mem_filter.mp ((complementary_slackness (optimal _).1 (optimal _).2).1
    (Finset.mem_filter.mpr ⟨by simp,hk⟩))).2

/-- If all inactive actions have strict slack, both positive supports
eventually agree exactly with the limiting supports. -/
theorem supports_stable {b : Flat n n} {B : ℕ → Flat n n}
    (hu : BothUniqueAt (readBoard b) (v (readBoard b))) (hB : Tendsto B atTop (𝓝 b))
    (er : support (p (readBoard b)) = tightRows (readBoard b) (v (readBoard b)) (q (readBoard b)))
    (ec : support (q (readBoard b)) = tightCols (readBoard b) (v (readBoard b)) (p (readBoard b))) :
    ∀ᶠ k in atTop, support (p (readBoard (B k))) = support (p (readBoard b)) ∧
      support (q (readBoard (B k))) = support (q (readBoard b)) := by
  classical
  obtain ⟨hp,hq,hv⟩ := selector_tendsto hu hB
  have rs (i : Fin n) : ∀ᶠ k in atTop,
      (i ∈ support (p (readBoard (B k))) ↔ i ∈ support (p (readBoard b))) := by
    by_cases h : i ∈ support (p (readBoard b))
    · filter_upwards [((tendsto_pi_nhds.mp hp) i).eventually (lt_mem_nhds (Finset.mem_filter.mp h).2)] with k hk
      exact iff_of_true (Finset.mem_filter.mpr ⟨by simp,hk⟩) h
    · have strict : rowPay (readBoard b) (q (readBoard b)) i < v (readBoard b) :=
        lt_of_le_of_ne ((optimal _).2.2 i) (fun he => h (er ▸ Finset.mem_filter.mpr ⟨by simp,he⟩))
      have pay : Tendsto (fun k => rowPay (readBoard (B k)) (q (readBoard (B k))) i) atTop
          (𝓝 (rowPay (readBoard b) (q (readBoard b)) i)) :=
        tendsto_finset_sum _ fun j _ => ((tendsto_pi_nhds.mp hB) (i,j)).mul ((tendsto_pi_nhds.mp hq) j)
      filter_upwards [pay.eventually_lt hv strict] with k hk
      exact iff_of_false (fun hi => hk.ne (Finset.mem_filter.mp ((complementary_slackness
        (optimal _).1 (optimal _).2).1 hi)).2) h
  have cs (j : Fin n) : ∀ᶠ k in atTop,
      (j ∈ support (q (readBoard (B k))) ↔ j ∈ support (q (readBoard b))) := by
    by_cases h : j ∈ support (q (readBoard b))
    · filter_upwards [((tendsto_pi_nhds.mp hq) j).eventually (lt_mem_nhds (Finset.mem_filter.mp h).2)] with k hk
      exact iff_of_true (Finset.mem_filter.mpr ⟨by simp,hk⟩) h
    · have strict : v (readBoard b) < colPay (readBoard b) (p (readBoard b)) j :=
        lt_of_le_of_ne ((optimal _).1.2 j) (fun he => h (ec ▸ Finset.mem_filter.mpr ⟨by simp,he.symm⟩))
      have pay : Tendsto (fun k => colPay (readBoard (B k)) (p (readBoard (B k))) j) atTop
          (𝓝 (colPay (readBoard b) (p (readBoard b)) j)) :=
        tendsto_finset_sum _ fun i _ => ((tendsto_pi_nhds.mp hp) i).mul ((tendsto_pi_nhds.mp hB) (i,j))
      filter_upwards [hv.eventually_lt pay strict] with k hk
      exact iff_of_false (fun hj => hk.ne' (Finset.mem_filter.mp ((complementary_slackness
        (optimal _).1 (optimal _).2).2 hj)).2) h
  filter_upwards [eventually_all.mpr rs,eventually_all.mpr cs] with k hr hc
  exact ⟨Finset.ext hr,Finset.ext hc⟩

end GameUniqueness.PoissonBridge
