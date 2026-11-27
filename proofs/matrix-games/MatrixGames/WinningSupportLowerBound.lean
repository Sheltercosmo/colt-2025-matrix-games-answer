import MatrixGames.IndependentBasisTests
import MatrixGames.RectangularRankDefect

/-! A winning strategy cannot typically use few actions. A support and its
defining tight rows decide a vertex. Every other row has to pass an
independent one-sided test, also for purely atomic input laws. -/
namespace GameUniqueness.WinningSupport
open Set MeasureTheory Filter
open scoped BigOperators ENNReal

theorem point_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (w : Fin (n+1) → ℝ) (hw : IsStrategy w) (a : ℝ≥0∞) (ha : ∀ x, μ {x} ≤ a) (v : ℝ) :
    (Measure.pi fun _ : Fin (n+1) => μ) {r | rowDot r w = v} ≤ a := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    have hh := hw.2
    simp [h] at hh
  let b := fun d : Fin n → ℝ => ∑ j, d j*w (i.succAbove j)
  let E : Set ((Fin n → ℝ) × ℝ) := {z | z.2*w i+b z.1 = v}
  have hm : MeasurableSet E := by
    apply measurableSet_eq_fun _ measurable_const
    dsimp [b]; fun_prop
  have h := fresh_test_le (Measure.pi fun _ : Fin n => μ) μ hm a (fun d =>
    (measure_mono (t := {(v-b d)/w i}) (fun x hx => (eq_div_iff hi).mpr
      (by change x*w i+b d=v at hx; linarith))).trans (ha _))
  let f := fun r : Fin (n+1) → ℝ => (fun j : Fin n => r (i.succAbove j),r i)
  have he : {r | rowDot r w = v} = f ⁻¹' E := by
    ext r
    change (∑ j, r j*w j) = v ↔ r i*w i+∑ j, r (i.succAbove j)*w (i.succAbove j) = v
    rw [Fin.sum_univ_succAbove _ i]
  rwa [he,(iid_delete_chart μ i).measure_preimage hm.nullMeasurableSet]

theorem pass_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ}
    (w : Fin (n+1) → ℝ) (hw : IsStrategy w) (a : ℝ≥0∞) (ha : a ≤ 1)
    (atoms : ∀ x, μ {x} ≤ a) {v : ℝ} (hv : v ≤ 0) :
    (Measure.pi fun _ : Fin (n+1) => μ) {r | rowDot r w ≤ v} ≤ ENNReal.ofReal ((1+a.toReal)/2) := by
  let ν := Measure.pi fun _ : Fin (n+1) => μ
  let f := fun r => rowDot r w
  have hf : Measurable f := by dsimp [f,rowDot]; fun_prop
  let L := {r | f r ≤ 0}
  let U := {r | 0 ≤ f r}
  have hU : MeasurableSet U := measurableSet_le measurable_const hf
  have href := BandLaw.preserve_coordinates μ (fun (_ : Fin (n+1)) x => -x) (fun _ => sym)
  have pre : (fun (x : Fin (n+1) → ℝ) j => -x j) ⁻¹' U = L := by
    ext r; simp [U,L,f,rowDot,neg_mul,Finset.sum_neg_distrib]
  have he := congrArg ENNReal.toReal (href.measure_preimage hU.nullMeasurableSet)
  rw [pre] at he
  change ν.real L = ν.real U at he
  have mass := measureReal_union_add_inter (μ := ν) (s := L) hU
  have h₁ : L ∪ U = univ := by ext r; simp [L,U,le_total]
  have h₂ : L ∩ U = {r | rowDot r w = 0} := by
    ext r
    change f r ≤ 0 ∧ 0 ≤ f r ↔ f r = 0
    exact le_antisymm_iff.symm
  rw [h₁,h₂,measureReal_univ_eq_one] at mass
  have pt := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha) (point_le μ w hw a atoms 0)
  change ν.real {r | rowDot r w = 0} ≤ a.toReal at pt
  have hl : ν.real L ≤ (1+a.toReal)/2 := by linarith
  apply (measure_mono (t := L) (fun r hr => le_trans hr hv)).trans
  simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top ν L)] using ENNReal.ofReal_le_ofReal hl

def sparseWinner (n d : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    v ≤ 0 ∧ (support q).card ≤ d}

theorem sparse_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ≥0∞) (ha : a ≤ 1)
    (atoms : ∀ x, μ {x} ≤ a) (n d : ℕ) :
    iidColumns μ (n+1) (sparseWinner (n+1) d) ≤
      ((maskBall (∅ : Finset (Fin (n+1))) d).card : ℝ≥0∞)^2 *
        ENNReal.ofReal ((1+a.toReal)/2)^(n+1-d) := by
  classical
  let ν := Measure.pi fun _ : Fin (n+1) => μ
  let B := maskBall (∅ : Finset (Fin (n+1))) d
  have emp (I : Finset (Fin (n+1))) : symmDiff I ∅ = I := symmDiff_bot I
  let θ := ENNReal.ofReal ((1+a.toReal)/2)
  have hθ : θ ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top ha
    rw [ENNReal.toReal_one] at h
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  let H : Set ((((Fin (n+1) → ℝ) × ℝ)) × (Fin (n+1) → ℝ)) := {z | rowDot z.2 z.1.1 ≤ z.1.2}
  have hH : MeasurableSet H := by
    apply measurableSet_le _ measurable_fst.snd
    unfold rowDot; fun_prop
  let D := fun k : BasisMasks (Fin (n+1)) (Fin (n+1)) => BasisTests.tests ν k.1 k.2 k.1ᶜ H θ
  have inc : sparseWinner (n+1) d ⊆ ⋃ k ∈ B ×ˢ B, D k := by
    rintro A ⟨v,p,q,hp,hq,hv,hs⟩
    obtain ⟨I,_,hI,hpack⟩ := BasisTests.recover hp hq
    refine Set.mem_iUnion₂.mpr ⟨(I,support q),?_,?_⟩
    · simpa [B,maskBall,emp,hI] using (And.intro hs hs)
    · change ν {r | rowDot r (pack (I,support q) A).1 ≤ (pack (I,support q) A).2} ≤ θ ∧ _
      constructor
      · rw [hpack]
        exact pass_le μ sym q hq.1.1 a ha atoms hv
      · intro i _
        change rowDot (A i) (pack (I,support q) A).1 ≤ (pack (I,support q) A).2
        rw [hpack]; exact hq.1.2 i
  have bd (k) (hk : k ∈ B ×ˢ B) : iidColumns μ (n+1) (D k) ≤ θ^(n+1-d) := by
    apply (BasisTests.test_bound ν k.1 k.2 k.1ᶜ disjoint_compl_right H hH θ).trans
    have hi : k.1.card ≤ d := by
      simpa [B,maskBall,emp] using (Finset.mem_product.mp hk).1
    rw [Finset.card_compl,Fintype.card_fin]
    exact pow_le_pow_right_of_le_one' hθ (Nat.sub_le_sub_left hi _)
  calc
    _ ≤ _ := (measure_mono inc).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ B ×ˢ B, θ^(n+1-d) := Finset.sum_le_sum bd
    _ = _ := by simp [B,θ,nsmul_eq_mul,pow_two]

/-- A uniform bound strictly below one on point masses follows from the
absence of a point of mass one, even for countably supported laws. -/
theorem atom_ceiling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ, μ {x} < 1) : ∃ a : ℝ≥0∞, a < 1 ∧ ∀ x : ℝ, μ {x} ≤ a := by
  classical
  by_cases all : ∀ x : ℝ, μ {x} ≤ (1/2:ℝ≥0∞)
  · exact ⟨1/2,by norm_num,all⟩
  push_neg at all
  obtain ⟨x,hx⟩ := all
  refine ⟨μ {x},hμ x,fun y => ?_⟩
  by_cases h : y = x
  · simp [h]
  have inc : ({y} : Set ℝ) ⊆ ({x} : Set ℝ)ᶜ := by simpa using Ne.symm h
  have hmass := measure_mono (μ := μ) inc
  rw [prob_compl_eq_one_sub (measurableSet_singleton x)] at hmass
  exact hmass.trans (tsub_le_iff_right.mpr (by
    calc (1:ℝ≥0∞) = 1/2+1/2 := (ENNReal.add_halves 1).symm
         _ ≤ _ := add_le_add hx.le hx.le))

/-- For every fixed symmetric nondegenerate law, including a purely
discrete law, the probability of a winning column vertex with sublinear
support decays exponentially, uniformly for support up to δ times size. -/
theorem sparse_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hμ : ∀ x : ℝ, μ {x} < 1) :
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ n d : ℕ, (d:ℝ) ≤ δ*(n+1) →
      (iidColumns μ (n+1)).real (sparseWinner (n+1) d) ≤ Real.exp (-c*(n+1)) := by
  obtain ⟨a,ha,hat⟩ := atom_ceiling μ hμ
  let θ := (1+a.toReal)/2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have ht : θ < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt (ha.trans ENNReal.one_lt_top))
      ENNReal.one_ne_top).mpr ha
    rw [ENNReal.toReal_one] at h
    dsimp [θ]; linarith
  let l := -Real.log θ
  have hl : 0 < l := neg_pos.mpr (Real.log_neg hθ ht)
  obtain ⟨δ,hδ,Hδ⟩ := small_entropy (l/8) (by positivity)
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),l/4,by positivity,?_⟩
  intro n d hd
  let N := n+1
  let B := (maskBall (∅ : Finset (Fin N)) d).card
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hd' : (d:ℝ) ≤ min δ (1/2)*(N:ℝ) := by simpa [N] using hd
  have hb : (B:ℝ) ≤ Real.exp ((l/8)*N) :=
    Hδ N d ∅ (hd'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN))
  have half : (d:ℝ) ≤ (1/2:ℝ)*N := hd'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  have hdN : d ≤ N := by exact_mod_cast (show (d:ℝ) ≤ N by linarith)
  have bd := sparse_bound μ sym a ha.le hat n d
  have bd' := ENNReal.toReal_mono (b := (B:ℝ≥0∞)^2*ENNReal.ofReal θ^(N-d))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) bd
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hθ.le] at bd'
  have pw : θ^(N-d) = Real.exp (-(l*((N:ℝ)-d))) := by
    dsimp [l]; rw [neg_mul,neg_neg,mul_comm,← Nat.cast_sub hdN,Real.exp_nat_mul,Real.exp_log hθ]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg B) hb 2)
    (pow_nonneg hθ.le (N-d))
  rw [pw,← Real.exp_nat_mul,← Real.exp_add] at hh
  rw [pw] at bd'
  apply bd'.trans (hh.trans (Real.exp_le_exp.mpr ?_))
  change (2:ℝ)*((l/8)*N) + -(l*((N:ℝ)-d)) ≤ -(l/4)*(n+1)
  have hn : (N:ℝ) = n+1 := by simp [N]
  rw [← hn]; nlinarith [mul_le_mul_of_nonneg_left half hl.le]

end GameUniqueness.WinningSupport
