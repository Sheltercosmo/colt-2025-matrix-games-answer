import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Strict sign patterns of central linear hyperplanes, allowing repeated
hyperplanes and zero forms. A redundant selected equation reverses the sign
in the deletion–restriction recursion. -/
open Set
open Classical
namespace GameUniqueness.Arrangements
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def pos (f : Form E) : Set E := {x | 0 < f x}
def neg (f : Form E) : Set E := {x | f x < 0}

private noncomputable def hit (K : Submodule ℝ E) (C : Set E) : ℤ := by
  classical
  exact if ∃ x ∈ K, x ∈ C then 1 else 0

private theorem crossing (K : Submodule ℝ E) (C : Set E) (hC : IsOpen C)
    (f : Form E) (hn : ¬ K ≤ (LinearMap.ker f.toLinearMap)) (x : E) (hx : x ∈ K) (hxc : x ∈ C) (hz : f x = 0) :
    (∃ y ∈ K, y ∈ C ∩ pos f) ∧ (∃ y ∈ K, y ∈ C ∩ neg f) := by
  classical
  have hex : ∃ y ∈ K, f y ≠ 0 := by
    by_contra! h
    exact hn (fun y hy => h y hy)
  obtain ⟨y, hy, hfy⟩ := hex
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp hC x hxc
  let a := ε / (2 * (‖y‖+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hnorm : ‖a • y‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hε, mul_nonneg hε.le (norm_nonneg y)]
  have hplus : x + a • y ∈ C := ball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)
  have hminus : x - a • y ∈ C := ball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)
  have plusK := K.add_mem hx (K.smul_mem a hy)
  have minusK := K.sub_mem hx (K.smul_mem a hy)
  rcases lt_or_gt_of_ne hfy with h | h
  · refine ⟨⟨_,minusK,hminus,?_⟩, ⟨_,plusK,hplus,?_⟩⟩
    · change 0 < f (x-a • y)
      simp [hz, smul_eq_mul, mul_neg_of_pos_of_neg ha h]
    · change f (x+a • y) < 0
      simp [hz, smul_eq_mul, mul_neg_of_pos_of_neg ha h]
  · refine ⟨⟨_,plusK,hplus,?_⟩, ⟨_,minusK,hminus,?_⟩⟩
    · change 0 < f (x+a • y)
      simp [hz, smul_eq_mul, mul_pos ha h]
    · change f (x-a • y) < 0
      simp [hz, smul_eq_mul, mul_pos ha h]

private theorem single_cut (K : Submodule ℝ E) (C : Set E)
    (hc : Convex ℝ C) (ho : IsOpen C) (f : Form E) :
    hit K (C ∩ pos f) + hit K (C ∩ neg f) =
      hit K C + (if K ≤ (LinearMap.ker f.toLinearMap) then (-1 : ℤ) else 1) * hit (K ⊓ (LinearMap.ker f.toLinearMap)) C := by
  classical
  by_cases hk : K ≤ (LinearMap.ker f.toLinearMap)
  · have hp : ¬∃ x ∈ K, x ∈ C ∩ pos f := by
      rintro ⟨x,hx,_,h⟩
      exact (ne_of_gt (show 0 < f x from h)) (hk hx)
    have hn : ¬∃ x ∈ K, x ∈ C ∩ neg f := by
      rintro ⟨x,hx,_,h⟩
      exact (ne_of_lt (show f x < 0 from h)) (hk hx)
    simp only [hit, if_pos hk, if_neg hp, if_neg hn, inf_eq_left.mpr hk, neg_one_mul, add_neg_cancel, add_zero]
  · have both : (∃ x ∈ K ⊓ (LinearMap.ker f.toLinearMap), x ∈ C) ↔
        (∃ x ∈ K, x ∈ C ∩ pos f) ∧ ∃ x ∈ K, x ∈ C ∩ neg f := by
      constructor
      · rintro ⟨x,hx,hxc⟩
        exact crossing K C ho f hk x hx.1 hxc hx.2
      · rintro ⟨⟨x,hx,hc₁,hp⟩,⟨y,hy,hc₂,hn⟩⟩
        have hc' := (K.convex.inter hc).linear_image f.toLinearMap
        have zeroIn : (0 : ℝ) ∈ f.toLinearMap '' ((K : Set E) ∩ C) :=
          hc'.ordConnected.out ⟨y,⟨hy,hc₂⟩,rfl⟩ ⟨x,⟨hx,hc₁⟩,rfl⟩
            (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨le_of_lt hn,le_of_lt hp⟩)
        obtain ⟨z,⟨hz,hzc⟩,he⟩ := zeroIn
        exact ⟨z,⟨hz,he⟩,hzc⟩
    have one : (∃ x ∈ K, x ∈ C) ↔
        (∃ x ∈ K, x ∈ C ∩ pos f) ∨ ∃ x ∈ K, x ∈ C ∩ neg f := by
      constructor
      · rintro ⟨x,hx,hxc⟩
        rcases lt_trichotomy (f x) 0 with h|h|h
        · exact Or.inr ⟨x,hx,hxc,h⟩
        · exact Or.inl (crossing K C ho f hk x hx hxc h).1
        · exact Or.inl ⟨x,hx,hxc,h⟩
      · rintro (⟨x,hx,hxc,_⟩|⟨x,hx,hxc,_⟩) <;> exact ⟨x,hx,hxc⟩
    simp only [hit, if_neg hk, one_mul, both, one]
    by_cases hp : ∃ x ∈ K, x ∈ C ∩ pos f <;>
      by_cases hn : ∃ x ∈ K, x ∈ C ∩ neg f <;> simp only [hp,hn] <;> decide

def cells : List (Form E) → List (Set E)
  | [] => [univ]
  | f :: fs => (cells fs).map (· ∩ pos f) ++ (cells fs).map (· ∩ neg f)

private theorem cells_good (fs : List (Form E)) (C : Set E) (h : C ∈ cells fs) :
    Convex ℝ C ∧ IsOpen C := by
  induction fs generalizing C with
  | nil => simp [cells] at h; subst C; exact ⟨convex_univ,isOpen_univ⟩
  | cons f fs ih =>
    simp only [cells, List.mem_append, List.mem_map] at h
    rcases h with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
    · exact ⟨(ih s hs).1.inter (convex_halfSpace_gt f.toLinearMap.isLinear _),
        (ih s hs).2.inter (isOpen_lt continuous_const f.continuous)⟩
    · exact ⟨(ih s hs).1.inter (convex_halfSpace_lt f.toLinearMap.isLinear _),
        (ih s hs).2.inter (isOpen_lt f.continuous continuous_const)⟩

noncomputable def strictCount (K : Submodule ℝ E) (fs : List (Form E)) : ℤ :=
  ((cells fs).map (hit K)).sum

theorem deletion_restriction (K : Submodule ℝ E) (f : Form E) (fs : List (Form E)) :
    strictCount K (f :: fs) = strictCount K fs +
      (if K ≤ (LinearMap.ker f.toLinearMap) then (-1 : ℤ) else 1) * strictCount (K ⊓ (LinearMap.ker f.toLinearMap)) fs := by
  classical
  let w : ℤ := if K ≤ (LinearMap.ker f.toLinearMap) then -1 else 1
  have collect (L : List (Set E)) (h : ∀ C ∈ L, Convex ℝ C ∧ IsOpen C) :
      (L.map (fun C => hit K (C ∩ pos f))).sum + (L.map (fun C => hit K (C ∩ neg f))).sum =
      (L.map (hit K)).sum + w * (L.map (hit (K ⊓ (LinearMap.ker f.toLinearMap)))).sum := by
    induction L with
    | nil => simp
    | cons C L ih =>
      have hh := h C (List.mem_cons_self)
      have hx := single_cut K C hh.1 hh.2 f
      change _ = hit K C + w * hit (K ⊓ (LinearMap.ker f.toLinearMap)) C at hx
      have ht := ih (fun D hd => h D (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith
  simpa [strictCount, cells, List.map_map, Function.comp_def, w] using
    collect (cells fs) (cells_good fs)

variable [FiniteDimensional ℝ E]

def restrictSpace (K : Submodule ℝ E) : List (Form E) → Submodule ℝ E
  | [] => K
  | f :: fs => restrictSpace (K ⊓ LinearMap.ker f.toLinearMap) fs

def choices : List (Form E) → List (List (Form E))
  | [] => [[]]
  | f :: fs => choices fs ++ (choices fs).map (List.cons f)

private theorem drop_one (K : Submodule ℝ E) (f : Form E)
    (h : ¬K ≤ LinearMap.ker f.toLinearMap) :
    Module.finrank ℝ (K ⊓ LinearMap.ker f.toLinearMap : Submodule ℝ E) + 1 =
      Module.finrank ℝ K := by
  let g := f.toLinearMap.comp K.subtype
  have hn : g ≠ 0 := by
    intro hg
    exact h (fun x hx => show f x = 0 from DFunLike.congr_fun hg (⟨x,hx⟩ : K))
  have eq := (Submodule.comapSubtypeEquivOfLe
    (show K ⊓ LinearMap.ker f.toLinearMap ≤ K from inf_le_left)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at eq
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [LinearMap.ker_comp] at d
  omega

private theorem codim_le_length (K : Submodule ℝ E) (s : List (Form E)) :
    Module.finrank ℝ K ≤ s.length + Module.finrank ℝ (restrictSpace K s) := by
  induction s generalizing K with
  | nil => simp [restrictSpace]
  | cons f fs ih =>
    simp only [List.length_cons,restrictSpace]
    by_cases h : K ≤ LinearMap.ker f.toLinearMap
    · rw [inf_eq_left.mpr h]
      have := ih K
      omega
    · have := drop_one K f h
      have := ih (K ⊓ LinearMap.ker f.toLinearMap)
      omega

/-- Number of chosen equations minus the codimension of their common
kernel inside the starting subspace. -/
noncomputable def nullity (K : Submodule ℝ E) (s : List (Form E)) : ℕ :=
  s.length + Module.finrank ℝ (restrictSpace K s) - Module.finrank ℝ K

private theorem sign_step (K : Submodule ℝ E) (f : Form E) (s : List (Form E)) :
    (-1 : ℤ) ^ nullity K (f :: s) =
      (if K ≤ LinearMap.ker f.toLinearMap then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ nullity (K ⊓ LinearMap.ker f.toLinearMap) s := by
  by_cases h : K ≤ LinearMap.ker f.toLinearMap
  · rw [if_pos h,inf_eq_left.mpr h]
    have hs : nullity K (f::s) = nullity K s + 1 := by
      have := codim_le_length K s
      change s.length + 1 + Module.finrank ℝ (restrictSpace (K ⊓ LinearMap.ker f.toLinearMap) s)
        - Module.finrank ℝ K = (s.length + Module.finrank ℝ (restrictSpace K s) - Module.finrank ℝ K) + 1
      rw [inf_eq_left.mpr h]
      omega
    rw [hs,pow_succ,mul_comm]
  · rw [if_neg h,one_mul]
    have d := drop_one K f h
    congr 1
    simp only [nullity,List.length_cons,restrictSpace]
    omega

/-- A finite signed rank sum for all strict sign patterns; the sublist
enumeration preserves multiplicity when two hyperplanes coincide. -/
theorem strictCount_eq_rank_sum (K : Submodule ℝ E) (fs : List (Form E)) :
    strictCount K fs = ((choices fs).map (fun s => (-1 : ℤ) ^ nullity K s)).sum := by
  classical
  induction fs generalizing K with
  | nil =>
    have h : ∃ x ∈ K, x ∈ (Set.univ : Set E) := ⟨0,K.zero_mem,Set.mem_univ _⟩
    simp [strictCount,cells,hit,choices,nullity,restrictSpace,h]
    exact ⟨0,K.zero_mem⟩
  | cons f fs ih =>
    rw [deletion_restriction, ih, ih]
    simp only [choices,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      sign_step]
    congr 1
    induction choices fs with
    | nil => simp
    | cons a l ihl => simp only [List.map_cons,List.sum_cons,mul_add]; rw [ihl]

end GameUniqueness.Arrangements
