import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact sign-to-band counting on an arbitrary convex set. Both recursions
count binary choices, including choices which specify the same feasible set. -/
open Set
namespace GameUniqueness.Bands

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def lower (f : E →ₗ[ℝ] ℝ) (t : ℝ) : Set E := {x | f x ≤ t}
def upper (f : E →ₗ[ℝ] ℝ) (t : ℝ) : Set E := {x | -t ≤ f x}
def strip (f : E →ₗ[ℝ] ℝ) (t : ℝ) : Set E := lower f t ∩ upper f t

private theorem lower_convex (f : E →ₗ[ℝ] ℝ) (t : ℝ) :
    Convex ℝ (lower f t) := convex_halfSpace_le f.isLinear t
private theorem upper_convex (f : E →ₗ[ℝ] ℝ) (t : ℝ) :
    Convex ℝ (upper f t) := convex_halfSpace_ge f.isLinear (-t)

theorem strip_nonempty_iff (f : E →ₗ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C)
    {t : ℝ} (ht : 0 ≤ t) :
    (C ∩ strip f t).Nonempty ↔ (C ∩ lower f t).Nonempty ∧ (C ∩ upper f t).Nonempty := by
  constructor
  · rintro ⟨x, hx, hl, hu⟩
    exact ⟨⟨x, hx, hl⟩, ⟨x, hx, hu⟩⟩
  · rintro ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyu⟩⟩
    by_cases hxu : -t ≤ f x
    · exact ⟨x, hx, hxl, hxu⟩
    by_cases hyl : f y ≤ t
    · exact ⟨y, hy, hyl, hyu⟩
    have hzero : (0 : ℝ) ∈ f '' C :=
      (hC.linear_image f).ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨by linarith, by linarith⟩)
    obtain ⟨z, hz, he⟩ := hzero
    exact ⟨z, hz, show f z ≤ t by simpa [he] using ht,
      show -t ≤ f z by rw [he]; linarith⟩

noncomputable def hit (C : Set E) : ℕ := by
  classical
  exact if C.Nonempty then 1 else 0

theorem one_row (f : E →ₗ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C)
    {t : ℝ} (ht : 0 ≤ t) :
    hit (C ∩ lower f t) + hit (C ∩ upper f t) = hit C + hit (C ∩ strip f t) := by
  classical
  have eitherSide : C.Nonempty ↔
      (C ∩ lower f t).Nonempty ∨ (C ∩ upper f t).Nonempty := by
    constructor
    · rintro ⟨x,hx⟩
      by_cases h : f x ≤ t
      · exact Or.inl ⟨x,hx,h⟩
      · exact Or.inr ⟨x,hx,show -t ≤ f x by linarith⟩
    · rintro (⟨x,hx,_⟩ | ⟨x,hx,_⟩) <;> exact ⟨x,hx⟩
  simp only [hit, eitherSide, strip_nonempty_iff f hC ht]
  by_cases hL : (C ∩ lower f t).Nonempty <;>
    by_cases hU : (C ∩ upper f t).Nonempty <;> simp [hL,hU]

noncomputable def signCount (t : ℝ) (fs : List (E →ₗ[ℝ] ℝ)) (C : Set E) : ℕ :=
  match fs with
  | [] => hit C
  | f :: tail => signCount t tail (C ∩ lower f t) + signCount t tail (C ∩ upper f t)

noncomputable def bandCount (t : ℝ) (fs : List (E →ₗ[ℝ] ℝ)) (C : Set E) : ℕ :=
  match fs with
  | [] => hit C
  | f :: tail => bandCount t tail C + bandCount t tail (C ∩ strip f t)

private theorem sign_split {t : ℝ} (ht : 0 ≤ t) (fs : List (E →ₗ[ℝ] ℝ))
    (f : E →ₗ[ℝ] ℝ) (C : Set E) (hC : Convex ℝ C) :
    signCount t fs (C ∩ lower f t) + signCount t fs (C ∩ upper f t) =
      signCount t fs C + signCount t fs (C ∩ strip f t) := by
  induction fs generalizing C with
  | nil => exact one_row f hC ht
  | cons g tail ih =>
    have hL := ih (C ∩ lower g t) (hC.inter (lower_convex g t))
    have hU := ih (C ∩ upper g t) (hC.inter (upper_convex g t))
    have swap (L R : Set E) : (C ∩ L) ∩ R = (C ∩ R) ∩ L := by
      ext x
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    simp only [signCount]
    rw [swap (lower f t) (lower g t), swap (lower f t) (upper g t),
      swap (upper f t) (lower g t), swap (upper f t) (upper g t),
      swap (strip f t) (lower g t), swap (strip f t) (upper g t)]
    omega

theorem signCount_eq_bandCount {t : ℝ} (ht : 0 ≤ t)
    (fs : List (E →ₗ[ℝ] ℝ)) (C : Set E) (hC : Convex ℝ C) :
    signCount t fs C = bandCount t fs C := by
  induction fs generalizing C with
  | nil => rfl
  | cons f tail ih =>
    rw [signCount, bandCount, sign_split ht tail f C hC, ih C hC,
      ih (C ∩ strip f t) (hC.inter ((lower_convex f t).inter (upper_convex f t)))]

end GameUniqueness.Bands
