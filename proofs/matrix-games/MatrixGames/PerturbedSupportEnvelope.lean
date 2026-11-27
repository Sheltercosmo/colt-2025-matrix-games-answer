import MatrixGames.BoundedAtomlessPerturbations
import MatrixGames.GaussianPerturbationCoupling
import MatrixGames.AttainedSupportRange

/-! The support on a nearby nondegenerate board is trapped between the
small-support and the tight-constraint witnesses on its limit board. The two
closed witnesses can use different optimal pairs. -/
namespace GameUniqueness.PerturbedSupportEnvelope
open Set Filter Real MeasureTheory ActualDeletion ActualSupport PoissonBridge Selector BoundedSmoothing
open scoped Topology

def good (N d : ℕ) : Set (Flat N N) := {A |
  (∀ p, RowOptimalAt (readBoard A) (v (readBoard A)) p →
    (tightCols (readBoard A) (v (readBoard A)) p).card ≤ (support p).card+d) ∧
  (∀ q, ColOptimalAt (readBoard A) (v (readBoard A)) q →
    (tightRows (readBoard A) (v (readBoard A)) q).card ≤ (support q).card+d)}

def envelope (N k : ℕ) : Set (Flat N N) := smallPair N k ∩ TightFace.witness N k

theorem closed_envelope (N k : ℕ) [Nonempty (Fin N)] : IsClosed (envelope N k) :=
  (closed_smallPair N k).inter (TightFace.closed_witness N k)

theorem of_equal_support {N : ℕ} [Nonempty (Fin N)] (B : Flat N N)
    (eq : (support (q (readBoard B))).card=K (readBoard B)) : B∈envelope N (K (readBoard B)) := by
  have h := optimal (readBoard B)
  exact ⟨⟨_,_,_,h.1,h.2,le_rfl,eq.le⟩,TightFace.mem_of_supports h.1 h.2 le_rfl eq.ge⟩

/-- Every original optimizer's support size lies in [k-2d,k+d] whenever k
is the common support size of an arbitrarily close regular board. -/
theorem interval {N k d : ℕ} [Nonempty (Fin N)] {A : Flat N N} (hg : A∈good N d)
    (hk : A∈envelope N k) {w : Fin N → ℝ}
    (hw : RowOptimalAt (readBoard A) (v (readBoard A)) w ∨
      ColOptimalAt (readBoard A) (v (readBoard A)) w) :
    k ≤ (support w).card+2*d ∧ (support w).card ≤ k+d := by
  obtain ⟨⟨u,p₀,q₀,hp₀,hq₀,sp,sq⟩,⟨v',p₁,q₁,hp₁,hq₁,rows,cols⟩⟩ := hk
  have op := optimal (readBoard A)
  have h := saddle_value_unique (A:=readBoard A) hp₁ hq₁ op.1 op.2
  have h' := saddle_value_unique hp₀ hq₀ op.1 op.2
  subst v'; subst u
  rcases hw with hp | hq
  · have c₁ := (Finset.card_le_card (complementary_slackness hp hq₁).2).trans (hg.1 w hp)
    have c₂ := (Finset.card_le_card (complementary_slackness hp hq₀).1).trans (hg.2 q₀ hq₀)
    have b₁ := rows.trans (hg.2 q₁ hq₁)
    omega
  · have c₁ := (Finset.card_le_card (complementary_slackness hp₁ hq).1).trans (hg.2 w hq)
    have c₂ := (Finset.card_le_card (complementary_slackness hp₀ hq).2).trans (hg.1 p₀ hp₀)
    have b₁ := cols.trans (hg.1 p₁ hp₁)
    omega

/-- Upper semicontinuity of the finite-valued set of closed support envelopes. -/
theorem near_envelope {N : ℕ} [Nonempty (Fin N)] (A : Flat N N) :
    ∀ᶠ B in 𝓝 A, (support (q (readBoard B))).card=K (readBoard B) →
      A∈envelope N (K (readBoard B)) := by
  classical
  let L := Fin (N+1)
  have keep (k : L) : ∀ᶠ B in 𝓝 A, B∈envelope N k.val → A∈envelope N k.val := by
    by_cases h : A∈envelope N k.val
    · exact .of_forall fun _ _ => h
    filter_upwards [(closed_envelope N k.val).isOpen_compl.mem_nhds h] with B hb
    exact fun hk => (hb hk).elim
  filter_upwards [Filter.eventually_all.mpr keep] with B h eq
  have bd : K (readBoard B) ≤ N := by
    simpa [K] using (Finset.card_le_univ (support (p (readBoard B))))
  exact h ⟨_,Nat.lt_succ_of_le bd⟩ (of_equal_support B eq)

theorem near_actual {N d : ℕ} [Nonempty (Fin N)] {A : Flat N N} (hg : A∈good N d) :
    ∀ᶠ B in 𝓝 A, (support (q (readBoard B))).card=K (readBoard B) →
      |(K (readBoard B):ℝ)-(K (readBoard A):ℝ)|≤2*(d:ℝ) := by
  filter_upwards [near_envelope A] with B h eq
  obtain ⟨up,dn⟩ := interval hg (h eq) (Or.inl (optimal (readBoard A)).1)
  change _ ≤ K (readBoard A)+2*d at up
  change K (readBoard A) ≤ K (readBoard B)+d at dn
  have u : (K (readBoard B):ℝ)≤K (readBoard A)+2*(d:ℝ) := by exact_mod_cast up
  have l : (K (readBoard A):ℝ)≤K (readBoard B)+(d:ℝ) := by exact_mod_cast dn
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) d],by linarith⟩

def discrepant {N : ℕ} (d : ℕ) (A B : Flat N N) : Prop :=
  ∃ j : ℕ, SupportRange.occurs A j ∧ 2*(d:ℝ) < |(K (readBoard B):ℝ)-j|

theorem near_all {N d : ℕ} [Nonempty (Fin N)] {A : Flat N N} (hg : A∈good N d) :
    ∀ᶠ B in 𝓝 A, (support (q (readBoard B))).card=K (readBoard B) → ¬discrepant d A B := by
  filter_upwards [near_envelope A] with B h eq
  rintro ⟨j,⟨v',x,y,hx,hy,size⟩,far⟩
  have vv := saddle_value_unique (A:=readBoard A) hx hy (optimal _).1 (optimal _).2
  subst v'
  have h : K (readBoard B)≤j+2*d ∧ j≤K (readBoard B)+d := by
    rcases size with rfl | rfl
    · exact interval hg (h eq) (Or.inl hx)
    · exact interval hg (h eq) (Or.inr hy)
  have u : (K (readBoard B):ℝ) ≤ j+2*(d:ℝ) := by exact_mod_cast h.1
  have l : (j:ℝ) ≤ K (readBoard B)+(d:ℝ) := by exact_mod_cast h.2
  exact not_lt_of_ge (abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) d],by linarith⟩) far

/-- Fixed-dimensional probability estimate on the bounded noise coupling.
The deterministic amplitude sequence is arbitrary and can be chosen as small
as necessary independently at each board dimension. -/
theorem coupled (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} [Nonempty (Fin N)]
    (d : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0<a k) (lim : Tendsto a atTop (𝓝 0)) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k in atTop, (source μ (Fin N × Fin N)).real
      {z | discrepant d (original z) (perturbed (a k) z)} ≤ (law μ N N).real (good N d)ᶜ+ε := by
  let I := Fin N × Fin N
  let P := source μ I
  letI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  let A : (I → ℝ×ℝ) → Flat N N := original
  let B : ℕ → (I → ℝ×ℝ) → Flat N N := fun k => perturbed (a k)
  let E := fun k => {z | discrepant d (A z) (B k z)}
  let G := {z | ∀ k, (support (q (readBoard (B k z)))).card=K (readBoard (B k z))}
  have mp := original_pres μ I
  have mb (k : ℕ) := perturbed_pres μ I (a k)
  have mr : Measurable (@readBoard (Fin N) (Fin N)) := by unfold readBoard; fun_prop
  have me (k) : MeasurableSet (E k) := by
    change MeasurableSet {z | ∃ j : ℕ, SupportRange.occurs (A z) j ∧ 2*(d:ℝ) < |(K (readBoard (B k z)):ℝ)-j|}
    simp only [Set.setOf_exists,Set.setOf_and]
    refine MeasurableSet.iUnion fun j => (mp.measurable (SupportRange.measurable_occurs j)).inter ?_
    exact measurableSet_lt measurable_const (((Measurable.of_discrete.comp
      ((measurable_K.comp mr).comp (mb k).measurable)).sub_const (j:ℝ)).abs)
  have gg : ∀ᵐ z ∂P, z∈G := by
    apply ae_all_iff.mpr
    intro k
    let ν := smooth μ (a k)
    letI : NoAtoms ν := noAtoms μ (ha k).ne'
    have H := iid_atomless_unique_equal_support (R:=Fin N) (C:=Fin N) ν
    filter_upwards [(mb k).quasiMeasurePreserving.ae H] with z hz
    obtain ⟨v',hu,p',q',hp,hq,eq⟩ := hz
    obtain ⟨_,pe,qe⟩ := eq_of_unique (A:=readBoard (B k z)) hu hp hq
    change (support (q (readBoard (B k z)))).card=(support (p (readBoard (B k z)))).card
    rw [pe,qe]; exact eq.symm
  let D := (A ⁻¹' (good N d)ᶜ) ∪ Gᶜ
  have vanish (z : I → ℝ×ℝ) (h : z∉D) : ∀ᶠ k : ℕ in atTop, z∉E k := by
    have hg : A z∈good N d := by simpa [D,not_or] using (show ¬ z∈A ⁻¹' (good N d)ᶜ from fun s => h (Or.inl s))
    have hG : z∈G := not_not.mp (fun s => h (Or.inr s))
    have limit : Tendsto (fun k => B k z) atTop (𝓝 (A z)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa only [B,A,perturbed,original,cell,zero_mul,add_zero] using
        (tendsto_const_nhds (x:=(z i).1)).add (lim.mul_const (arctan (z i).2/2))
    filter_upwards [limit.eventually (near_all hg)] with k hk
    exact hk (hG k)
  have upper : P.real D ≤ (law μ N N).real (good N d)ᶜ := by
    apply (measureReal_union_le _ _).trans
    have n : P Gᶜ=0 := ae_iff.mp gg
    rw [show P.real Gᶜ=0 by simp only [Measure.real,n,ENNReal.toReal_zero],add_zero]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (mp.measure_preimage_le _)
  filter_upwards [eventual_probability_le P E me D vanish he] with k hk
  exact hk.trans (add_le_add_right upper ε)

theorem diagonal (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℕ → ℕ) :
    ∃ A : Schedule, ∀ n : ℕ, (source μ (Fin (n+1) × Fin (n+1))).real
      {z | discrepant (d n) (original z) (perturbed (A.amplitude (n+1)) z)}
      ≤ (law μ (n+1) (n+1)).real (good (n+1) (d n))ᶜ+((n+1:ℕ):ℝ)⁻¹ := by
  let a := fun j : ℕ => ((j+1:ℕ):ℝ)⁻¹
  have pos (j : ℕ) : 0<a j := by dsimp [a]; positivity
  have lim : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have pick (n : ℕ) := ((coupled μ (N:=n+1) (d n) a pos lim (ε:=a n) (pos n)).and
    (lim.eventually_lt_const (radius_pos (Nat.succ_pos n)))).exists
  choose j bound cap using pick
  let step : ℕ → ℝ := fun N => a (j (N-1))
  have h (n : ℕ) : step (n+1)=a (j n) := rfl
  let plan : Schedule := ⟨step,fun {_} _ => pos _,squeeze_zero
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pos _).le)
    (fun n => mul_le_mul_of_nonneg_left (h n ▸ (cap n).le) (Nat.cast_nonneg _)) radius_small⟩
  exact ⟨plan,fun n => bound n⟩

end GameUniqueness.PerturbedSupportEnvelope
