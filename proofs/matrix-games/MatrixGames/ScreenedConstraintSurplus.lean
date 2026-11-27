import MatrixGames.SymmetricSupportWindow
import MatrixGames.PerturbedSupportEnvelope

/-! A point-probability test at the normal of each recovered basis. Large
fresh-row atoms at surplus vertices are the only arithmetic event left in
the resulting two-sided fixed-excess estimate. -/
namespace GameUniqueness.ScreenedSurplus
open MeasureTheory Set Finset Filter AtomicBridge ActualDeletion ActualSupport Selector
open scoped Classical Topology

/-- The bound applies to all vertices passing the fresh-row point test,
independently of how many other vertices fail that test. -/
theorem tested_excess (μ : Measure ℝ) [IsProbabilityMeasure μ] (N D : ℕ)
    {c : ℝ} (hc : 0<c) (room : Real.log 8+1 ≤ D*c) :
    (iidColumns μ N).real (screenedGap μ N D (Real.exp (-c*N))) ≤ Real.exp (-(N:ℝ)) := by
  have h := screenedGap_cost μ N D (Real.exp (-c*N)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg N)))
  apply h.trans
  rw [Nat.ceil_natCast,show (8:ℝ)^N = Real.exp ((N:ℝ)*Real.log 8) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) N)]

/-- A remaining candidate must be optimal, have linear support and more
than D excess equations, and have a large fresh-row atom at its own value. -/
def unresolved (μ : Measure ℝ) (N D : ℕ) (a c : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    a*N ≤ ((support q).card:ℝ) ∧ (support q).card+D < (tightRows A v q).card ∧
    Real.exp (-c*N) < (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v}}

private theorem col_bound (μ : Measure ℝ) {N D : ℕ} {a c u : ℝ}
    {A : Fin N → Fin N → ℝ} {p q} (hp : RowOptimalAt A u p) (hq : ColOptimalAt A u q)
    (allLarge : ∀ w, ColOptimalAt A u w → a*N ≤ ((support w).card:ℝ))
    (away : A ∉ screenedGap μ N D (Real.exp (-c*N)) ∪ unresolved μ N D a c) :
    (tightRows A u q).card ≤ (support q).card+D := by
  obtain ⟨w,hw,more,smaller⟩ := TightFace.col_vertex_of_face hq
  have h₁ := Finset.card_le_card more
  have h₂ := Finset.card_le_card smaller
  apply le_of_not_gt
  intro h
  have far : (support w).card+D < (tightRows A u w).card := by omega
  apply away
  by_cases passes : (Measure.pi fun _ : Fin N => μ).real {r | rowDot r w=u} ≤ Real.exp (-c*N)
  · exact Or.inl ⟨u,p,w,hp,hw,Nat.cast_le.mpr (by omega),passes⟩
  · exact Or.inr ⟨u,p,w,hp,hw,allLarge w hw.1,far,lt_of_not_ge passes⟩

/-- Finite-dimensional reduction to the actual two-sided optimal faces. -/
theorem raw_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n D : ℕ) (a c : ℝ)
    (hc : 0<c) (room : Real.log 8+1 ≤ D*c) :
    let N := n+1
    (law μ N N).real (PerturbedSupportEnvelope.good N D)ᶜ ≤
      (law μ N N).real {z | (SupportRange.smallest z:ℝ) < a*N} +
        2*(Real.exp (-(N:ℝ))+(iidColumns μ N).real (unresolved μ N D a c)) := by
  let N := n+1
  let W : Set (Flat N N) := {z | a*N ≤ (SupportRange.smallest z:ℝ)}
  let E := screenedGap μ N D (Real.exp (-c*N)) ∪ unresolved μ N D a c
  have det (z : Flat N N) (hz : z∈W) (hg : readBoard z∉E) (hd : dual (readBoard z)∉E) :
      z ∉ (PerturbedSupportEnvelope.good N D)ᶜ := by
    let A := readBoard z
    let u := v A
    have op := optimal A
    have lo : a*N ≤ (SupportRange.smallest z:ℝ) := hz
    have large (p q : Fin N → ℝ) (hp : RowOptimalAt A u p) (hq : ColOptimalAt A u q) :
        a*N ≤ ((support p).card:ℝ) ∧ a*N ≤ ((support q).card:ℝ) := by
      exact ⟨lo.trans (Nat.cast_le.mpr (SupportRange.mem_interval (b:=z)
        ⟨u,p,q,hp,hq,Or.inl rfl⟩).1),lo.trans (Nat.cast_le.mpr (SupportRange.mem_interval (b:=z)
        ⟨u,p,q,hp,hq,Or.inr rfl⟩).1)⟩
    apply not_not_intro
    constructor
    · intro w hw
      have hr : RowOptimalAt (dual A) (-u) (q A) := ⟨op.2.1,fun i => by
        simpa [colPay,rowPay,dual,mul_comm,Finset.sum_neg_distrib] using neg_le_neg (op.2.2 i)⟩
      simpa only [tightRows_dual] using col_bound μ hr ((colOptimalAt_dual A u w).mpr hw)
        (fun t ht => (large t _ ((colOptimalAt_dual A u t).mp ht) op.2).1) hd
    · intro w hw
      exact col_bound μ op.1 hw (fun t ht => (large _ t op.1 ht).2) hg
  have h := MixedUniqueness.two_sided_bound μ sym N _ W E det
  have com : Wᶜ = {z | (SupportRange.smallest z:ℝ)<a*N} := by
    ext z
    change (¬ a*N ≤ (SupportRange.smallest z:ℝ)) ↔ _
    exact not_le
  rw [com] at h
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((measureReal_union_le _ _).trans (add_le_add_right (tested_excess μ N D hc room) _)) zero_le_two) _)

/-- Exponential rarity of the remaining structured surplus vertices implies
a fixed excess for all strategies, with exponentially small probability of failure. -/
theorem exponential_of_unresolved (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ≠Measure.dirac 0)
    {a c : ℝ} (ha : a < 1/2) (hc : 0<c) (D : ℕ) (room : Real.log 8+1 ≤ D*c)
    {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (bad : ∀ᶠ n : ℕ in atTop, let N := n+1
      (iidColumns μ N).real (unresolved μ N D a c) ≤ C*Real.exp (-b*N)) :
    ∃ T > (0:ℝ), ∃ t > (0:ℝ), ∀ᶠ n : ℕ in atTop, let N := n+1
      (law μ N N).real (PerturbedSupportEnvelope.good N D)ᶜ ≤ T*Real.exp (-t*N) := by
  obtain ⟨r,hr,R,hR,win⟩ := general_support_window μ sym nonzero (1/2-a) (sub_pos.mpr ha)
  let t := min r (min b 1)
  refine ⟨R+2*(1+C),by positivity,t,lt_min hr (lt_min hb zero_lt_one),?_⟩
  filter_upwards [win,bad] with n hw hbad
  let N := n+1
  let z := Real.exp (-t*N)
  have dec (u : ℝ) (hu : t≤u) : Real.exp (-u*N) ≤ z := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg N))
  have hlo : (law μ N N).real {x | (SupportRange.smallest x:ℝ) < a*N} ≤ R*z := by
    apply ((measureReal_mono ?_).trans hw).trans (mul_le_mul_of_nonneg_left (dec r (min_le_left ..)) hR.le)
    exact fun x hx => Or.inr (Or.inl (by simpa only [sub_sub_cancel] using hx))
  have hresolved := hbad.trans (mul_le_mul_of_nonneg_left
    (dec b ((min_le_right ..).trans (min_le_left ..))) hC.le)
  have hunit : Real.exp (-(N:ℝ))≤z := by
    simpa only [neg_one_mul] using dec 1 ((min_le_right ..).trans (min_le_right ..))
  apply (raw_bound μ sym n D a c hc room).trans
  exact (add_le_add hlo (mul_le_mul_of_nonneg_left (add_le_add hunit hresolved) zero_le_two)).trans_eq (by ring)

end GameUniqueness.ScreenedSurplus
