import MatrixGames.EquilibriumCertificates.BinaryEquilibriumGeometry
import MatrixGames.EquilibriumCertificates.PayoffCubeLottery

/-! # Distance to the mixed cycles and a four-answer certificate

For a two-by-two game the two closed cycle cones have an explicit nearest
point. Every smaller open cube therefore admits the four pure answers as
a common lottery. The last result gives its cost in the original experiment. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Real Finset Set CommonAnswer AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section

def closedCycle (A : Board) : Prop :=
  max (A 0 1) (A 1 0) ≤ min (A 0 0) (A 1 1) ∨ max (A 0 0) (A 1 1) ≤ min (A 0 1) (A 1 0)

theorem mixed_closed {A : Board} (ha : mixed A) : closedCycle A := by
  unfold closedCycle; simp only [max_le_iff,le_min_iff]
  unfold mixed pNum qNum interaction at ha
  rcases ha with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · left; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · right; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def diagonalShift (A : Board) (w : ℝ) : Board :=
  fun i j => if i=j then A i j+w else A i j-w

theorem cycleDistance_nonneg (A : Board) : 0 ≤ cycleDistance A := by
  unfold cycleDistance
  exact div_nonneg (le_min (le_max_left _ _) (le_max_left _ _)) (by norm_num)

private theorem cone_inequalities (a b d e r : ℝ) :
    max a b-min d e ≤ r ↔ (a-d ≤ r ∧ a-e ≤ r) ∧ (b-d ≤ r ∧ b-e ≤ r) := by
  rcases le_total a b with h|h <;> rcases le_total d e with g|g <;>
    simp only [max_eq_left h,max_eq_right h,min_eq_left g,min_eq_right g] <;>
    constructor
  all_goals first | (intro z; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
                  | (rintro ⟨⟨s,t⟩,u,v⟩; linarith)

theorem distance_le_of_cycle {A B : Board} {r : ℝ} (inside : cube A r B)
    (cycle : closedCycle B) : cycleDistance A ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (inside 0 0)
  have cmp (i j k l : Fin 2) (h : B i j ≤ B k l) : A i j-A k l ≤ 2*r := by
    obtain ⟨a,b⟩ := abs_le.mp (inside i j); obtain ⟨c,d⟩ := abs_le.mp (inside k l); linarith
  unfold closedCycle at cycle
  simp only [max_le_iff,le_min_iff] at cycle
  unfold cycleDistance
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rcases cycle with ⟨⟨a,b⟩,c,d⟩|⟨⟨a,b⟩,c,d⟩
  · apply (min_le_left _ _).trans
    apply max_le (by linarith)
    rw [mul_comm,cone_inequalities]
    exact ⟨⟨cmp _ _ _ _ a,cmp _ _ _ _ c⟩,cmp _ _ _ _ b,cmp _ _ _ _ d⟩
  · apply (min_le_right _ _).trans
    apply max_le (by linarith)
    rw [mul_comm,cone_inequalities]
    exact ⟨⟨cmp _ _ _ _ a,cmp _ _ _ _ c⟩,cmp _ _ _ _ b,cmp _ _ _ _ d⟩

theorem nearest_closedCycle (A : Board) :
    ∃ B, cube A (cycleDistance A) B ∧ closedCycle B := by
  let r := cycleDistance A
  have hr : 0 ≤ r := cycleDistance_nonneg A
  have shift (w : ℝ) (ab : |w|=r) : cube A r (diagonalShift A w) := by
    intro i j; unfold diagonalShift
    split <;> simp [sub_sub_cancel_left,ab]
  have dec : max (A 0 1) (A 1 0)-min (A 0 0) (A 1 1) ≤ 2*r ∨
      max (A 0 0) (A 1 1)-min (A 0 1) (A 1 0) ≤ 2*r := by
    dsimp [r,cycleDistance]
    rw [show ∀ a:ℝ, 2*(a/2)=a by intro; ring]
    rcases le_total (max 0 (max (A 0 1) (A 1 0)-min (A 0 0) (A 1 1)))
      (max 0 (max (A 0 0) (A 1 1)-min (A 0 1) (A 1 0))) with e|e
    · rw [min_eq_left e]; exact Or.inl (le_max_right _ _)
    · rw [min_eq_right e]; exact Or.inr (le_max_right _ _)
  rcases dec with up|down
  · refine ⟨diagonalShift A r,shift _ (abs_of_nonneg hr),Or.inl ?_⟩
    obtain ⟨⟨a,b⟩,c,d⟩ := (cone_inequalities ..).mp up
    simp [diagonalShift,max_le_iff,le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · refine ⟨diagonalShift A (-r),shift _ (by rw [abs_neg,abs_of_nonneg hr]),Or.inr ?_⟩
    obtain ⟨⟨a,b⟩,c,d⟩ := (cone_inequalities ..).mp down
    simp [diagonalShift,max_le_iff,le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem pure_below_distance {A B : Board} {r : ℝ} (inside : cube A r B)
    (small : r < cycleDistance A) : pureSaddle B := by
  by_contra no
  exact (not_le.mpr small) (distance_le_of_cycle inside (mixed_closed ((no_pure_iff B).mp no)))

def corners : Finset (Answer 2 2) :=
  {(mix 0,mix 0),(mix 0,mix 1),(mix 1,mix 0),(mix 1,mix 1)}

theorem corners_card : corners.card ≤ 4 := by
  classical
  unfold corners
  exact (card_insert_le _ _).trans (by
    have a := card_insert_le (mix 0,mix 1) ({(mix 1,mix 0),(mix 1,mix 1)} : Finset (Answer 2 2))
    have b := card_insert_le (mix 1,mix 0) ({(mix 1,mix 1)} : Finset (Answer 2 2))
    simp only [Finset.card_singleton] at b; omega)

theorem pure_corner_upper (A : Board) {r ε α : ℝ} {c : ℝ≥0}
    (hr : 0 < r) (small : r < cycleDistance A) (he : 0 < ε) (hc : 0 < c)
    (ha : 0 < α) (ha8 : α ≤ 1/8) :
    pointwise A c ε (1-α) ≤ ENNReal.ofReal (32*α*CubeTest.batch 2 2 r c) := by
  classical
  have cover (B : Board) (inside : cube A r B) : ∃ x∈corners, Good B ε x.1 x.2 := by
    obtain ⟨p,hp,q,hq,g⟩ := pure_below_distance inside small
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq
    refine ⟨(mix p,mix q),?_,g.1,g.2.1,fun i => (g.2.2.1 i).trans he.le,fun j => (g.2.2.2 j).trans he.le⟩
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp [corners]
  have sz : (corners.card:ℝ) ≤ 4 := by exact_mod_cast corners_card
  exact (CubeTest.lottery_cost A corners hr hc he ha (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_left sz ha.le]) cover).trans_eq (by congr 1; ring)

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
