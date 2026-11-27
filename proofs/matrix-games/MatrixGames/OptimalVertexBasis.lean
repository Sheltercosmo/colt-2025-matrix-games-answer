import MatrixGames.SaddleUniquenessGeometry
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Finset.Option

/-! Extract a square determining set of actual tight payoff rows of an optimal vertex. -/

namespace GameUniqueness
open scoped BigOperators
open Matrix

private theorem select_rows {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ)
    (H : ∀ y, M.mulVec y = 0 → y = 0) :
    ∃ S : Finset X, S.card = Fintype.card Y ∧
      ∀ y, (∀ i ∈ S, M.mulVec y i = 0) → y = 0 := by
  classical
  have hinj : Function.Injective M.mulVec :=
    LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr H)
  have hy : LinearIndependent ℝ M.transpose.row := Matrix.mulVec_injective_iff.mp hinj
  have hry := hy.rank_matrix
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hry
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ M.row
  letI := Finite.of_injective a ha
  letI := Fintype.ofFinite κ
  let e : κ ↪ X := ⟨a, ha⟩
  let S := Finset.univ.map e
  have hκ := linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Set.finrank, hsp, hry] at hκ
  refine ⟨S, by simpa [S] using hκ, ?_⟩
  intro y hh
  let f : (Y → ℝ) →ₗ[ℝ] ℝ := ∑ j, y j • LinearMap.proj j
  have heval (i : X) : f (M.row i) = M.mulVec y i := by
    simp [f, Matrix.mulVec, dotProduct, Matrix.row, mul_comm]
  have hh' : Submodule.span ℝ (Set.range (M.row ∘ a)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change f (M.row (a k)) = 0
    rw [heval]
    exact hh _ (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  rw [hsp] at hh'
  apply H
  funext i
  exact (heval i).symm.trans (hh' (Submodule.subset_span (Set.mem_range_self i)))

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The distinguished row is the mass equation, and the distinguished column
is the unknown common payoff. -/
def bordered (A : R → C → ℝ) (I : Finset R) (J : Finset C) : Matrix (Option I) (Option J) ℝ
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some i, some j => A i j

private theorem supported_sum (J : Finset C) (d : C → ℝ) (h : ∀ j, j ∉ J → d j = 0) :
    (∑ j : J, d j) = ∑ j, d j := calc
  _ = ∑ j ∈ J, d j := by rw [← Finset.sum_attach J, Finset.attach_eq_univ]
  _ = ∑ j, d j := Finset.sum_subset (Finset.subset_univ _) fun _ _ hk => h _ hk

theorem optimal_vertex_square_basis {A : R → C → ℝ} {v : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : IsVertex (ColOptimalAt A v) q) :
    ∃ I : Finset R, I ⊆ tightRows A v q ∧ I.card = (support q).card ∧
      Function.Injective (bordered A I (support q)).mulVec := by
  classical
  let J := support q
  let T := tightRows A v q
  let M := bordered A T J
  have hqoff (j : C) (hj : j ∉ J) : q j = 0 := by
    refine le_antisymm (le_of_not_gt fun h => hj ?_) (hq.1.1.1 j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have eval₀ (y : Option J → ℝ) : M.mulVec y none = ∑ j : J, y (some j) := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_option, bordered]
  have eval₁ (y : Option J → ℝ) (i : T) :
      M.mulVec y (some i) = -y none + ∑ j : J, A i j * y (some j) := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_option, bordered]
  have hker (y : Option J → ℝ) (hy : M.mulVec y = 0) : y = 0 := by
    let d := fun j : C => if h : j ∈ J then y (some ⟨j,h⟩) else 0
    have doff (j : C) (hj : j ∉ J) : d j = 0 := by simp [d, hj]
    have don (j : J) : d j = y (some j) := by simp [d, j.property]
    have hm : ∑ j, d j = 0 := by
      rw [← supported_sum J d doff]
      simp_rw [don]
      exact (eval₀ y).symm.trans (congrFun hy none)
    have ht (i : R) (hi : i ∈ T) : rowPay A d i = y none := by
      unfold rowPay
      rw [← supported_sum J _ (fun j hj => by simp [doff j hj])]
      simp_rw [don]
      have h₁ := (eval₁ y ⟨i,hi⟩).symm.trans (congrFun hy (some ⟨i,hi⟩))
      change -y none + ∑ j : J, A i j * y (some j) = 0 at h₁
      linarith
    have hzero (j : C) (hh : q j = 0) : d j = 0 := doff j (fun hj =>
      ((Finset.mem_filter.mp hj).2 : 0 < q j).ne' hh)
    obtain ⟨hy₀, hd⟩ := active_vertex_kernel hp hq hm hzero ht
    funext k
    cases k with
    | none => exact hy₀
    | some j => exact (don j).symm.trans (hd j)
  obtain ⟨S, hScard, hS⟩ := select_rows M hker
  let w : Option J → ℝ := fun j => j.elim v (fun k => q k)
  have hn : none ∈ S := by
    by_contra hnone
    have hw := hS w (by
      intro k hk
      cases k with
      | none => exact (hnone hk).elim
      | some i =>
        rw [eval₁]
        change -v + (∑ j : J, A i j * q j) = 0
        rw [supported_sum J (fun j => A i j * q j) (fun j hj => by simp [hqoff j hj])]
        have hv := (Finset.mem_filter.mp i.property).2
        change rowPay A q i = v at hv
        linarith [show (∑ j, A i j*q j) = v from hv])
    have hsum := hq.1.1.2
    rw [← supported_sum J q hqoff] at hsum
    have hz (j : J) : q j = 0 := congrFun hw (some j)
    simp [hz] at hsum
  let I : Finset R := (Finset.eraseNone S).map (Function.Embedding.subtype (fun i => i ∈ T))
  have hIT : I ⊆ T := by
    rintro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hIcard : I.card = J.card := by
    have e := congrArg Finset.card (Finset.map_some_eraseNone S)
    simp only [Finset.card_map, Finset.card_erase_of_mem hn] at e
    simp only [Fintype.card_option, Fintype.card_coe] at hScard
    simp [I, e, hScard]
  refine ⟨I, hIT, hIcard, ?_⟩
  change Function.Injective (bordered A I J).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro y hy
  apply hS y
  intro k hk
  cases k with
  | none =>
    simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_option, bordered] using congrFun hy none
  | some i =>
    have hi : (i : R) ∈ I := Finset.mem_map.mpr ⟨i, Finset.mem_eraseNone.mpr hk, rfl⟩
    simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_option, bordered] using
      congrFun hy (some ⟨i, hi⟩)

end GameUniqueness
