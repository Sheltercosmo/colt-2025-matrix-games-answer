import MatrixGames.LargeBindingSetSurplus
import MatrixGames.TightConstraintsUnderSmoothing

/-! Unconditional exponential uniqueness for symmetric laws with total atomic
mass strictly below one half, including singular mixed distributions. -/
namespace GameUniqueness.MixedUniqueness
open MeasureTheory Set AtomicBridge
open scoped ENNReal

def strongBoard (N : ℕ) (a : ℝ) : Set (TightFace.Flat N) :=
  {b | let A := fun i j => b (i,j)
       ∃ v p q, BothUniqueAt A v ∧ RowOptimalAt A v p ∧ ColOptimalAt A v q ∧
         support p = tightRows A v q ∧ support q = tightCols A v p ∧
         (support p).card = (support q).card ∧ a*N ≤ ((support q).card:ℝ)}

theorem witness_strong {N : ℕ} {b : TightFace.Flat N}
    {a : ℝ} (hw : b ∈ TightFace.witness N ⌈a*N⌉₊)
    (hc : (fun i j => b (i,j)) ∉ longSurplus N a)
    (hr : dual (fun i j => b (i,j)) ∉ longSurplus N a) :
    b ∈ strongBoard N a := by
  let A := fun i j => b (i,j)
  obtain ⟨v,p₀,q₀,hp₀,hq₀,ht₀,hs₀⟩ := hw
  obtain ⟨q,hq,hqr⟩ := TightFace.col_vertex_preserving hq₀
  obtain ⟨p,hp,hpc⟩ := TightFace.row_vertex_preserving hp₀
  have ht : a*N ≤ ((tightRows A v q).card:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (ht₀.trans (Finset.card_le_card hqr)))
  have hs : a*N ≤ ((tightCols A v p).card:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hs₀.trans (Finset.card_le_card hpc)))
  have r : (tightRows A v q).card ≤ (support q).card :=
    le_of_not_gt (fun h => hc ⟨v,p,q,hp.1,hq,h,ht⟩)
  have c : (tightCols A v p).card ≤ (support p).card := by
    apply le_of_not_gt
    intro h
    apply hr
    refine ⟨-v,q,p,⟨hq.1.1,fun i => ?_⟩,?_,?_,?_⟩
    · simpa [colPay,rowPay,dual,mul_comm,Finset.sum_neg_distrib] using neg_le_neg (hq.1.2 i)
    · simpa only [IsVertex,colOptimalAt_dual] using hp
    · simpa only [tightRows_dual] using h
    · simpa only [tightRows_dual] using hs
  obtain ⟨h₁,h₂⟩ := complementary_slackness hp.1 hq.1
  have l₁ := Finset.card_le_card h₁
  have l₂ := Finset.card_le_card h₂
  change (support p).card ≤ (tightRows A v q).card at l₁
  change (support q).card ≤ (tightCols A v p).card at l₂
  have er : (tightRows A v q).card = (support q).card := by omega
  have ec : (tightCols A v p).card = (support p).card := by omega
  obtain ⟨hu,sp,sq⟩ := unique_of_simple_vertices hp hq er ec
  exact ⟨v,p,q,hu,hp.1,hq.1,sp,sq,by omega,er ▸ ht⟩

theorem strong_unique {N : ℕ} {b : TightFace.Flat N} {a : ℝ} (h : b ∈ strongBoard N a) :
    UniqueEqualSupport (fun i j => b (i,j)) := by
  obtain ⟨v,p,q,hu,hp,hq,_,_,he,_⟩ := h
  exact ⟨v,hu,p,q,hp,hq,he⟩

/-- Finite dimension reduction on the actual iid board. The long surplus
event may be bounded in outer measure. -/
theorem two_sided_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (N : ℕ)
    (S W : Set (TightFace.Flat N)) (E : Set (Fin N → Fin N → ℝ))
    (good : ∀ b ∈ W, (fun i j => b (i,j)) ∉ E → dual (fun i j => b (i,j)) ∉ E → b ∉ S) :
    (Measure.pi (fun _ : Fin N × Fin N => μ)).real S ≤
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real Wᶜ + 2*(iidColumns μ N).real E := by
  classical
  let ν := iidColumns μ N
  letI : IsProbabilityMeasure ν := ⟨by simp [ν,iidColumns,Measure.pi_univ]⟩
  let ξ := Measure.pi fun _ : Fin N × Fin N => μ
  let row := Measure.pi fun _ : Fin N => μ
  let F := fun A : Fin N → Fin N → ℝ => fun ij : Fin N × Fin N => A ij.1 ij.2
  have hi : F ⁻¹' S ⊆ (F ⁻¹' Wᶜ) ∪ E ∪ dual ⁻¹' E := by
    intro A hb
    by_contra! h
    have h' : ¬ ((F A ∉ W ∨ A ∈ E) ∨ dual A ∈ E) := h
    have hw : F A ∈ W := Classical.byContradiction fun hn => h' (Or.inl (Or.inl hn))
    exact good _ hw (fun hh => h' (Or.inl (Or.inr hh))) (fun hh => h' (Or.inr hh)) hb
  have hn : MeasurePreserving (fun A : Fin N → Fin N → ℝ => fun i j => -A i j) ν ν :=
    BandLaw.preserve_coordinates row _ (fun _ => BandLaw.preserve_coordinates μ _ (fun _ => sym))
  have hd : MeasurePreserving (dual (R := Fin N) (C := Fin N)) ν ν :=
    hn.comp (iidColumns_transpose μ N)
  have fm (S : Set (TightFace.Flat N)) : ν (F ⁻¹' S) = ξ S :=
    (iidColumns_flatten μ N).measure_preimage_equiv S
  have H : ξ S ≤ ξ Wᶜ + ν E + ν E := calc
    _ = ν (F ⁻¹' S) := (fm _).symm
    _ ≤ _ := (measure_mono hi).trans (measure_union_le _ _)
    _ ≤ (ν (F ⁻¹' Wᶜ) + ν E) + ν E :=
      add_le_add (measure_union_le _ _) (hd.measure_preimage_le E)
    _ = _ := by rw [fm]
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,measure_ne_top _ _⟩,measure_ne_top _ _⟩) H
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
    (measure_ne_top _ _),ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  change (ξ S).toReal ≤ (ξ Wᶜ).toReal + 2 * (ν E).toReal
  linarith

theorem strong_bad_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) (a : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) × Fin (n+1) => μ)).real (strongBoard (n+1) a)ᶜ ≤
      (Measure.pi (fun _ : Fin (n+1) × Fin (n+1) => μ)).real
        (TightFace.witness (n+1) ⌈a*((n+1:ℕ):ℝ)⌉₊)ᶜ +
        2*(iidColumns μ (n+1)).real (longSurplus (n+1) a) :=
  two_sided_bound μ sym _ _ _ _ fun _ w hc hr h => h (witness_strong w hc hr)

/-- Once excess tight constraints are rare on one side, duality and the
many-tight-constraints witness control both full optimal faces. -/
theorem exponential_strong_of_long (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ)
    (ha : 0 < a) (ha' : a < 1/2)
    (long : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0 < N →
      (iidColumns μ N).real (longSurplus N a) ≤ C*Real.exp (-c*N)) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0 < N →
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real (strongBoard N a)ᶜ ≤ C*Real.exp (-c*N) := by
  obtain ⟨c,hc,C,hC,H⟩ := long
  let e := (1/2-a)^2/16
  have he : 0 < e := div_pos (sq_pos_of_pos (sub_pos.mpr ha')) (by norm_num)
  refine ⟨min c e,lt_min hc he,4*Real.exp (1/4)+2*C,by positivity,?_⟩
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hb := strong_bad_le μ sym n a
  have hw := SmoothedTightWitness.iid_tight_witness μ sym (n+1) hN a ha ha'
  have hl := H (n+1) hN
  have hN₀ : 0 ≤ ((n+1:ℕ):ℝ) := Nat.cast_nonneg _
  have c' := mul_le_mul_of_nonneg_right (min_le_left c e) hN₀
  have e' := mul_le_mul_of_nonneg_right (min_le_right c e) hN₀
  let t := Real.exp (-(min c e)*((n+1:ℕ):ℝ))
  have h1 : Real.exp (1/4-((n+1:ℕ):ℝ)*(1/2-a)^2/16) ≤ Real.exp (1/4)*t := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [e] at e'; linarith)
  have h2 : Real.exp (-c*((n+1:ℕ):ℝ)) ≤ t := Real.exp_le_exp.mpr (by linarith)
  apply hb.trans
  change _ ≤ (4 * Real.exp (1/4)+2*C)*t
  apply (add_le_add hw (mul_le_mul_of_nonneg_left hl zero_le_two)).trans
  nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]

theorem exponential_strong (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ)
    (hd : (atomMass μ).toReal < a) (ha' : a < 1/2) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0 < N →
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real (strongBoard N a)ᶜ ≤ C*Real.exp (-c*N) :=
  exponential_strong_of_long μ sym a (ENNReal.toReal_nonneg.trans_lt hd) ha'
    (longSurplus_exponential μ a hd (by linarith))

theorem exponential_unique_equal_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hd : (atomMass μ).toReal < 1/2) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0 < N →
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real (badSupportBoards N) ≤ C*Real.exp (-c*N) := by
  obtain ⟨a,ha,hb⟩ := exists_between hd
  obtain ⟨c,hc,C,hC,H⟩ := exponential_strong μ sym a ha hb
  refine ⟨c,hc,C,hC,fun N hN => (measureReal_mono ?_).trans (H N hN)⟩
  exact fun _ hbad hgood => hbad (strong_unique hgood)

theorem exponential_nonunique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hd : (atomMass μ).toReal < 1/2) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0 < N →
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real (badBoards N) ≤ C*Real.exp (-c*N) := by
  obtain ⟨c,hc,C,hC,H⟩ := exponential_unique_equal_support μ sym hd
  exact ⟨c,hc,C,hC,fun N hN => (measureReal_mono (badBoards_subset_badSupportBoards N)).trans (H N hN)⟩

end GameUniqueness.MixedUniqueness
