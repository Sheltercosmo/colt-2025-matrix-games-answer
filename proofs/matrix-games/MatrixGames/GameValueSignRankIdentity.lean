import MatrixGames.ConvexHullBandLaw
import MatrixGames.StrictValueFeasibility
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Sum

namespace GameUniqueness.RankGame
open Set MeasureTheory Arrangements
open scoped BigOperators ENNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def region {n : ℕ} (fs : Fin n → Form E) (s : Fin n → Bool) : Set E :=
  {x | ∀ i, 0 < signScalar (s i) * fs i x}

private theorem sum_split {n : ℕ} (g : (Fin (n+1) → Bool) → ℤ) :
    ∑ s, g s = (∑ s, g (Fin.cons true s)) + ∑ s, g (Fin.cons false s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp g, Fintype.sum_prod_type]
  exact Fintype.sum_bool _

theorem sum_cells {n : ℕ} (fs : Fin n → Form E) (tail : List (Form E))
    (H : Set E → ℤ) :
    ((cells (List.ofFn fs ++ tail)).map H).sum =
      ∑ s : Fin n → Bool, ((cells tail).map (fun C => H (C ∩ region fs s))).sum := by
  induction n generalizing H with
  | zero =>
    have h (s : Fin 0 → Bool) : region fs s = Set.univ := by ext; simp [region]
    simp [h]
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append, cells, List.map_append, List.sum_append, sum_split]
    simp only [List.map_map,Function.comp_def]
    rw [ih, ih]
    have he (C : Set E) (s : Fin n → Bool) (b : Bool) :
        C ∩ region fs (Fin.cons b s) =
        (C ∩ region (fun i : Fin n => fs i.succ) s) ∩
          (if b then pos (fs 0) else neg (fs 0)) := by
      ext x
      cases b <;> simp [region,Fin.forall_fin_succ,signScalar,pos,neg] <;> tauto
    simp only [he, if_true, Bool.false_eq_true, if_false]

abbrev Board (n : ℕ) := BandLaw.Board n

def flipBoard {n : ℕ} (r c : Fin n → Bool) (b : Board n) : Board n :=
  fun j i => flipped (fun i j => b j i) r c i j

noncomputable def rowForms {n k : ℕ} (b : Fin n → Fin k → ℝ) (i : Fin k) : Form (Fin n → ℝ) :=
  -((LinearMap.proj i).comp (Matrix.mulVecLin (fun i j => b j i))).toContinuousLinearMap

def colForms {n : ℕ} (j : Fin n) : Form (Fin n → ℝ) :=
  ContinuousLinearMap.proj j

noncomputable def gameArrangement {n k : ℕ} (b : Fin n → Fin k → ℝ) : List (Form (Fin n → ℝ)) :=
  List.ofFn (rowForms b) ++ List.ofFn colForms

noncomputable def gameRankSum {n k : ℕ} (b : Fin n → Fin k → ℝ) : ℤ :=
  ((choices (gameArrangement b)).map (fun s => (-1 : ℤ) ^ nullity ⊤ s)).sum

/-- Number of exact sign flips giving negative value, retaining all degeneracies. -/
theorem signed_board_count {n : ℕ} (hn : 0 < n) (b : Board n) :
    (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if boardValue hn (flipBoard r c b) < 0 then 1 else 0 : ℤ)) = gameRankSum b := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have eq_neg (r c : Fin n → Bool) :
      boardValue hn (flipBoard r c b) < 0 ↔
        (region colForms c ∩ region (rowForms b) r).Nonempty := by
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn (flipBoard r c b)
    rw [flipped_negative_iff (fun i j => b j i) r c hp hq]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    change signScalar (r i) * rowPay (fun i j => b j i) x i < 0 ↔
      0 < signScalar (r i) * -rowPay (fun i j => b j i) x i
    simp
  let H := fun C : Set (Fin n → ℝ) => if ∃ x ∈ (⊤ : Submodule ℝ (Fin n → ℝ)), x ∈ C then (1 : ℤ) else 0
  have h₁ := sum_cells (rowForms b) (List.ofFn colForms) H
  have h₂ (r : Fin n → Bool) := sum_cells (colForms (n := n)) [] (fun C => H (C ∩ region (rowForms b) r))
  simp only [List.append_nil] at h₂
  simp_rw [h₂] at h₁
  change _ = ((choices (gameArrangement b)).map _).sum
  rw [← strictCount_eq_rank_sum]
  change _ = ((cells (List.ofFn (rowForms b) ++ List.ofFn colForms)).map H).sum
  rw [h₁]
  simp only [cells, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, univ_inter]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  simp [H, eq_neg, Set.Nonempty]

theorem iid_preserves_flipBoard (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (r c : Fin n → Bool) :
    MeasurePreserving (flipBoard r c) (iidColumns μ n) (iidColumns μ n) := by
  let g := fun (j i : Fin n) (x : ℝ) => signScalar (r i) * x * signScalar (c j)
  have hg (j i) : MeasurePreserving (g j i) μ μ := by
    cases hr : r i <;> cases hc : c j <;>
      first | simpa [g, hr, hc, signScalar] using hsymm
            | simpa [g, hr, hc, signScalar] using MeasurePreserving.id μ
  exact BandLaw.preserve_coordinates (Measure.pi fun _ : Fin n => μ)
    (fun j x i => g j i (x i)) (fun j => BandLaw.preserve_coordinates μ (g j) (hg j))

/-- The exact negative-value probability as the mean of the signed rank sum of
the coordinate and payoff forms. The integer rank sum is a nonnegative count. -/
theorem negative_value_rank_integral {n : ℕ} (hn : 0 < n) (ν : Measure (Board n))
    (hinv : ∀ r c : Fin n → Bool, MeasurePreserving (flipBoard r c) ν ν) :
    (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n * ν ((boardValue hn) ⁻¹' Iio 0)) =
      ∫⁻ b, ((gameRankSum b).toNat : ℝ≥0∞) ∂ν := by
  classical
  let S := (boardValue hn) ⁻¹' Iio 0
  have hS : MeasurableSet S := (measurable_boardValue hn) measurableSet_Iio
  let D := fun r c : Fin n → Bool => flipBoard r c ⁻¹' S
  have hD (r c) : MeasurableSet (D r c) := (hinv r c).measurable hS
  let F := fun (r c : Fin n → Bool) => (D r c).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (r c) : Measurable (F r c) := measurable_const.indicator (hD r c)
  have hpoint (b : Board n) : (∑ r, ∑ c, F r c b) = ((gameRankSum b).toNat : ℝ≥0∞) := by
    let m : ℕ := ∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      if boardValue hn (flipBoard r c b) < 0 then 1 else 0
    have e : (m : ℤ) = gameRankSum b := by
      simpa [m, apply_ite] using signed_board_count hn b
    rw [← e, Int.toNat_natCast]
    simp [m, F, D, S, Set.indicator_apply, apply_ite]
  rw [← lintegral_congr hpoint, lintegral_finset_sum _ (fun r _ => Finset.measurable_sum _ (fun c _ => hm r c))]
  have hrow (r : Fin n → Bool) : (∫⁻ b, ∑ c, F r c b ∂ν) = (2 : ℝ≥0∞)^n * ν S := by
    rw [lintegral_finset_sum _ (fun c _ => hm r c)]
    have hh (c) : (∫⁻ b, F r c b ∂ν) = ν S :=
      (lintegral_indicator_one (hD r c)).trans ((hinv r c).measure_preimage hS.nullMeasurableSet)
    simp [hh, Fintype.card_fun, nsmul_eq_mul]
  simp [hrow,Fintype.card_fun,nsmul_eq_mul,S]

theorem iid_negative_value_rank_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n) :
    (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n * iidColumns μ n ((boardValue hn) ⁻¹' Iio 0)) =
      ∫⁻ b, ((gameRankSum b).toNat : ℝ≥0∞) ∂(iidColumns μ n) :=
  negative_value_rank_integral hn _ (iid_preserves_flipBoard μ hsymm)

private theorem mem_restrictSpace (K : Submodule ℝ E) (fs : List (Form E)) (x : E) :
    x ∈ restrictSpace K fs ↔ x ∈ K ∧ ∀ f ∈ fs, f x = 0 := by
  induction fs generalizing K with
  | nil => simp [restrictSpace]
  | cons f fs ih =>
    rw [restrictSpace, ih]
    simp only [Submodule.mem_inf,LinearMap.mem_ker, List.mem_cons,forall_eq_or_imp]
    tauto

noncomputable def selectedForms {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :=
  I.toList.map (rowForms b) ++ Jᶜ.toList.map colForms

noncomputable def selectedMatrix {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :
    Matrix (↑I) (↑J) ℝ := fun i j => b j.1 i.1

private theorem selected_ker {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ restrictSpace ⊤ (selectedForms b I J) ↔
      (∀ i ∈ I, (∑ j, b j i * x j) = 0) ∧ ∀ j ∉ J, x j = 0 := by
  rw [mem_restrictSpace]
  simp only [selectedForms, Submodule.mem_top, true_and, List.mem_append, List.mem_map,
    Finset.mem_toList, Finset.mem_compl, forall_eq_or_imp]
  constructor
  · intro h
    constructor
    · intro i hi
      have hv := h (rowForms b i) (Or.inl ⟨i,hi,rfl⟩)
      exact neg_eq_zero.mp hv
    · exact fun j hj => h (colForms j) (Or.inr ⟨j,hj,rfl⟩)
  · rintro ⟨hI,hJ⟩ f (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact neg_eq_zero.mpr (hI i hi)
    · exact hJ j hj

private theorem restrict_sum {n k} (b : Fin n → Fin k → ℝ) (J : Finset (Fin n)) (x : Fin n → ℝ)
    (h : ∀ j ∉ J, x j = 0) (i : Fin k) :
    (∑ j : J, b j.1 i * x j.1) = ∑ j, b j i * x j := by
  rw [← Finset.sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => b j i * x j)]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [h j hj])

noncomputable def selectedKernelEquiv {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :
    restrictSpace ⊤ (selectedForms b I J) ≃ₗ[ℝ] LinearMap.ker (selectedMatrix b I J).mulVecLin where
  toFun x := ⟨fun j => x.1 j.1, by
    apply funext
    intro i
    obtain ⟨hI,hJ⟩ := (selected_ker b I J x.1).mp x.2
    exact (restrict_sum b J x.1 hJ i.1).trans (hI i.1 i.2)⟩
  invFun y := ⟨fun j => if hj : j ∈ J then y.1 ⟨j,hj⟩ else 0, by
    rw [selected_ker]
    have h₀ : ∀ j ∉ J, (if hj : j ∈ J then y.1 ⟨j,hj⟩ else 0) = 0 :=
      fun j hj => dif_neg hj
    refine ⟨?_, h₀⟩
    intro i hi
    rw [← restrict_sum b J _ h₀ i]
    simpa only [dif_pos (Subtype.property _)] using
      (show (∑ j : J, b j.1 i * y.1 j) = 0 from congrFun (LinearMap.mem_ker.mp y.2) ⟨i,hi⟩)⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ J
    · exact dif_pos hj
    · exact (dif_neg hj).trans (((selected_ker b I J x.1).mp x.2).2 j hj).symm
  right_inv y := by
    apply Subtype.ext
    funext j
    exact dif_pos j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For the chosen row and free-column masks the arrangement exponent is rows
minus the rank of the actual rectangular submatrix, including empty masks. -/
theorem submatrix_nullity {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :
    nullity ⊤ (selectedForms b I J) =
      I.card - Module.finrank ℝ (LinearMap.range (selectedMatrix b I J).mulVecLin) := by
  have h := (selectedMatrix b I J).mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi,Fintype.card_coe] at h
  rw [nullity, (selectedKernelEquiv b I J).finrank_eq]
  simp only [selectedForms, List.length_append, List.length_map, Finset.length_toList,
    Finset.card_compl,Fintype.card_fin,finrank_top,Module.finrank_pi]
  have hj : J.card ≤ n := by simpa using J.card_le_univ
  omega

private def indices {n : ℕ} (s : Fin n → Bool) := (List.finRange n).filter s

private theorem sum_selections {n : ℕ} (fs : Fin n → Form E) (tail : List (Form E))
    (H : List (Form E) → ℤ) :
    ((choices (List.ofFn fs ++ tail)).map H).sum =
      ∑ s : Fin n → Bool, ((choices tail).map (fun l => H ((indices s).map fs ++ l))).sum := by
  induction n generalizing H with
  | zero =>
    simp [indices]
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append, choices, List.map_append, List.sum_append, sum_split]
    simp only [List.map_map,Function.comp_def]
    rw [ih, ih]
    simp [indices, List.finRange_succ, List.filter_map, List.map_map,Function.comp_def,add_comm]

private noncomputable def subsetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun s := (indices s).toFinset
  invFun I := fun i => decide (i ∈ I)
  left_inv s := by funext i; cases h : s i <;> simp [indices,h]
  right_inv I := by ext i; simp [indices]

private noncomputable def freeEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) :=
  (subsetEquiv n).trans
    { toFun := fun S => Sᶜ, invFun := fun S => Sᶜ, left_inv := compl_compl, right_inv := compl_compl }

theorem gameRankSum_submatrices {n k : ℕ} (b : Fin n → Fin k → ℝ) :
    gameRankSum b = ∑ I : Finset (Fin k), ∑ J : Finset (Fin n),
      (-1 : ℤ) ^ (I.card - Module.finrank ℝ (LinearMap.range (selectedMatrix b I J).mulVecLin)) := by
  classical
  let H := fun s : List (Form (Fin n → ℝ)) => (-1 : ℤ) ^ nullity ⊤ s
  have h₁ := sum_selections (rowForms b) (List.ofFn colForms) H
  have h₂ (r : Fin k → Bool) := sum_selections (colForms (n := n)) []
    (fun l => H ((indices r).map (rowForms b) ++ l))
  simp only [List.append_nil] at h₂
  simp_rw [h₂] at h₁
  change ((choices (List.ofFn (rowForms b) ++ List.ofFn colForms)).map H).sum = _
  rw [h₁, ← (subsetEquiv k).sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [← (freeEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  simp only [choices,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.append_nil,H]
  rw [← submatrix_nullity]
  congr 1
  let fs := (indices r).map (rowForms b) ++ (indices c).map colForms
  let gs := selectedForms b (subsetEquiv k r) (freeEquiv n c)
  change nullity ⊤ fs = nullity ⊤ gs
  have hset (f) : f ∈ fs ↔ f ∈ gs := by
    simp [fs,gs,selectedForms,subsetEquiv,freeEquiv]
  have hlen {m : ℕ} (s : Fin m → Bool) : (indices s).toFinset.card = (indices s).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)
  have hl : fs.length = gs.length := by
    simp [fs,gs,selectedForms,subsetEquiv,freeEquiv,hlen]
  have hk : restrictSpace ⊤ fs = restrictSpace ⊤ gs := by
    ext x
    simp only [mem_restrictSpace, hset]
  have hd := congrArg (fun S : Submodule ℝ (Fin n → ℝ) => Module.finrank ℝ S) hk
  change Module.finrank ℝ (restrictSpace ⊤ fs) = Module.finrank ℝ (restrictSpace ⊤ gs) at hd
  unfold nullity
  rw [hl, hd]

theorem iid_negative_submatrix_rank_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n) :
    (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n * iidColumns μ n ((boardValue hn) ⁻¹' Iio 0)) =
      ∫⁻ b, ((∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        (-1 : ℤ) ^ (I.card - Module.finrank ℝ (LinearMap.range (selectedMatrix b I J).mulVecLin))).toNat : ℝ≥0∞)
          ∂(iidColumns μ n) := by
  simpa only [← gameRankSum_submatrices] using iid_negative_value_rank_integral μ hsymm hn

def reflected {n : ℕ} (b : Board n) : Board n := fun j i => -b i j

theorem reflected_value {n : ℕ} (hn : 0 < n) (b : Board n) :
    boardValue hn (reflected b) = -boardValue hn b := by
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  obtain ⟨p',q',hp',hq'⟩ := boardValue_spec hn (reflected b)
  apply saddle_value_unique hp' hq' (p' := q) (q' := p)
  · refine ⟨hq.1,fun j => ?_⟩
    simpa [reflected,colPay,rowPay,mul_neg,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hq.2 j)
  · refine ⟨hp.1,fun i => ?_⟩
    simpa [reflected,colPay,rowPay,neg_mul,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hp.2 i)

theorem positive_board_count {n : ℕ} (hn : 0 < n) (b : Board n) :
    (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if 0 < boardValue hn (flipBoard r c b) then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
  have e (r c : Fin n → Bool) : flipBoard c r (reflected b) = reflected (flipBoard r c b) := by
    ext j i
    dsimp [flipBoard, flipped, reflected]
    ring
  have h := (signed_board_count hn (reflected b)).trans (gameRankSum_submatrices (reflected b))
  simp_rw [e, reflected_value, neg_lt_zero] at h
  rw [Finset.sum_comm, h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  have hm : selectedMatrix (reflected b) J I = -(selectedMatrix b I J).transpose := rfl
  rw [hm]
  have hneg (M : Matrix (↑J) (↑I) ℝ) : (-M).mulVecLin = -M.mulVecLin := by
    ext x i
    simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  rw [hneg, LinearMap.range_neg]
  change (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).transpose.rank) = _
  rw [Matrix.rank_transpose]

private theorem parity_local {i j r : ℕ} (hi : r ≤ i) (hj : r ≤ j) :
    (1 : ℤ) + (-1 : ℤ) ^ (i+j) - (-1 : ℤ) ^ (i-r) - (-1 : ℤ) ^ (j-r) =
      if i % 2 = j % 2 ∧ (min i j - r) % 2 = 1 then 4 else 0 := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> norm_num <;> omega

def oddDefect {n : ℕ} (b : Board n) (I J : Finset (Fin n)) : Prop :=
  I.card % 2 = J.card % 2 ∧ (min I.card J.card - (selectedMatrix b I J).rank) % 2 = 1

theorem zero_board_count {n : ℕ} (hn : 0 < n) (b : Board n) :
    (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if boardValue hn (flipBoard r c b) = 0 then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℤ) else 0) := by
  classical
  let V := fun r c => boardValue hn (flipBoard r c b)
  have hneg := (signed_board_count hn b).trans (gameRankSum_submatrices b)
  have hpos := positive_board_count hn b
  have partition (r c) : (if V r c = 0 then (1 : ℤ) else 0) =
      1 - (if V r c < 0 then 1 else 0) - (if 0 < V r c then 1 else 0) := by
    rcases lt_trichotomy (V r c) 0 with h|h|h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, h.ne', not_lt_of_ge h.le]
  have hj : (∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card) = 0 := by
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simpa using Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.univ_nonempty (α := Fin n))
  have hcross : (∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (I.card + J.card)) = 0 := by
    simp_rw [pow_add, ← Finset.mul_sum, hj, mul_zero, Finset.sum_const_zero]
  change (∑ r, ∑ c, (if V r c = 0 then (1 : ℤ) else 0)) = _
  simp_rw [partition, Finset.sum_sub_distrib]
  dsimp only [V]
  rw [hneg,hpos]
  have hid (I J : Finset (Fin n)) := parity_local
    (show (selectedMatrix b I J).rank ≤ I.card by simpa using (selectedMatrix b I J).rank_le_card_height)
    (show (selectedMatrix b I J).rank ≤ J.card by simpa using (selectedMatrix b I J).rank_le_card_width)
  have step (I J : Finset (Fin n)) :
      (if oddDefect b I J then (4 : ℤ) else 0) =
      1 + (-1 : ℤ) ^ (I.card + J.card) - (-1 : ℤ) ^ (I.card - (selectedMatrix b I J).rank) -
        (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
    rw [hid]
    by_cases h : oddDefect b I J <;> simp_all [oddDefect]
  simp_rw [step,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hcross,add_zero]
  simp [Fintype.card_fun,Matrix.rank]

/-- With independent uniform row and column masks, the exact tie probability
is four times the mean conditional frequency of the parity-and-rank defect. -/
theorem iid_tie_rank_parity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n) :
    (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n * iidColumns μ n {b | boardValue hn b = 0}) =
      ∫⁻ b, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        (if oddDefect b I J then (4 : ℝ≥0∞) else 0) ∂(iidColumns μ n) := by
  classical
  let ν := iidColumns μ n
  let S : Set (Board n) := {b | boardValue hn b = 0}
  have hS : MeasurableSet S := (measurable_boardValue hn) (measurableSet_singleton 0)
  let D := fun r c : Fin n → Bool => flipBoard r c ⁻¹' S
  have hinv := iid_preserves_flipBoard μ hsymm (n := n)
  have hD (r c) : MeasurableSet (D r c) := (hinv r c).measurable hS
  let F := fun (r c : Fin n → Bool) => (D r c).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (r c) : Measurable (F r c) := measurable_const.indicator (hD r c)
  have hpoint (b : Board n) : (∑ r, ∑ c, F r c b) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℝ≥0∞) else 0) := by
    have hnat : (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if boardValue hn (flipBoard r c b) = 0 then 1 else 0 : ℕ)) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℕ) else 0) := by
      apply Int.ofNat_inj.mp
      simpa [apply_ite] using zero_board_count hn b
    have hc := congrArg (fun m : ℕ => (m : ℝ≥0∞)) hnat
    simpa [F,D,S,Set.indicator_apply,apply_ite] using hc
  rw [← lintegral_congr hpoint, lintegral_finset_sum _ (fun r _ => Finset.measurable_sum _ (fun c _ => hm r c))]
  have hrow (r : Fin n → Bool) : (∫⁻ b, ∑ c, F r c b ∂ν) = (2 : ℝ≥0∞)^n * ν S := by
    rw [lintegral_finset_sum _ (fun c _ => hm r c)]
    have hh (c) : (∫⁻ b, F r c b ∂ν) = ν S :=
      (lintegral_indicator_one (hD r c)).trans ((hinv r c).measure_preimage hS.nullMeasurableSet)
    simp [hh, Fintype.card_fun, nsmul_eq_mul]
  change _ = ∑ r, (∫⁻ b, ∑ c, F r c b ∂ν)
  simp [hrow,Fintype.card_fun,nsmul_eq_mul,S,ν]

end GameUniqueness.RankGame
