import MatrixGames.EquilibriumCertificates.BinaryMixedGeometry

/-! # Anisotropic packing windows around an arbitrary two-by-two board

An increase in the absolute interaction creates an entire rectangle of
interior equilibria. Every matrix in this rectangle is close to the target,
and each equilibrium weight stays a controlled distance from the boundary. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Set Real CommonAnswer
noncomputable section

def liftInteraction (h r : ℝ) := if 0≤h then h+10*r else h-10*r
def windowWidth (h r : ℝ) := r/(|h|+10*r)
def windowLeft (a u : ℝ) := max (2*u) (min (1-2*u) a)-u/2

theorem lift_properties (h : ℝ) {r : ℝ} (hr : 0<r) :
    |liftInteraction h r|=|h|+10*r ∧ |liftInteraction h r-h|=10*r := by
  by_cases hh : 0≤h
  · simp [liftInteraction,hh,abs_of_nonneg hh,abs_of_nonneg (show 0≤h+10*r by linarith),abs_of_pos hr,hr.le]
  · have he : h≤0 := le_of_not_ge hh
    simp [liftInteraction,hh,abs_of_nonpos he,abs_of_nonpos (show h-10*r≤0 by linarith),abs_of_pos hr,hr.le]; ring

theorem window_properties (h : ℝ) {r : ℝ} (hr : 0<r) :
    let u := windowWidth h r
    0<u ∧ u≤1/10 ∧ |liftInteraction h r| * u=r ∧ movement |h| r≤11*u := by
  let H := |h|
  have hon : 0≤H := abs_nonneg h
  have hp : 0<H+10*r := by linarith
  let u := windowWidth h r
  have up : 0<u := div_pos hr hp
  have eq : u*(H+10*r)=r := div_mul_cancel₀ _ hp.ne'
  have small : u≤1/10 := (div_le_iff₀ hp).2 (by linarith)
  refine ⟨up,small,?_,?_⟩
  · rw [(lift_properties h hr).1,mul_comm]; exact eq
  · change movement H r≤11*u
    by_cases order : H≤r
    · apply (movement_le_one H r).trans
      nlinarith only [eq,mul_le_mul_of_nonneg_left order up.le,hr]
    · have hpH := hr.trans_le (le_of_not_ge order)
      rw [movement,if_neg hpH.ne']
      apply (min_le_right ..).trans
      apply (div_le_iff₀ hpH).2
      nlinarith only [eq,mul_le_mul_of_nonneg_left (le_of_not_ge order) up.le]

theorem in_window {a u x : ℝ} (hu : 0<u) (small : u≤1/10) (ha : a∈Icc (0:ℝ) 1)
    (atx : x∈Icc (windowLeft a u) (windowLeft a u+u)) :
    x∈Icc (0:ℝ) 1 ∧ u≤edge x ∧ |x-a|≤(5/2)*u := by
  let center := max (2*u) (min (1-2*u) a)
  have xl : center-u/2≤x := atx.1; have xb : x≤center-u/2+u := atx.2
  have cl : 2*u≤center := le_max_left _ _
  have cb : center≤1-2*u := max_le (by linarith) (min_le_left _ _)
  have gap : |center-a|≤2*u := by
    have ⟨al,ab⟩ := ha
    dsimp [center]; rcases le_total a (1-2*u) with ai|ai
    · rw [min_eq_right ai]
      rcases le_total (2*u) a with s|s
      · rw [max_eq_right s,sub_self,abs_zero]; positivity
      · rw [max_eq_left s,abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left ai,max_eq_right (show 2*u≤1-2*u by linarith),abs_of_nonpos (by linarith)]; linarith
  have ⟨gl,gb⟩ := abs_le.mp gap
  exact ⟨⟨by linarith,by linarith⟩,le_min (by linarith) (by linarith),abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem edge_lipschitz (x a : ℝ) : edge a ≤ edge x + |x-a| := by
  unfold edge
  rcases le_total x (1-x) with j|j
  · rw [min_eq_left j]; linarith [min_le_left a (1-a),neg_abs_le (x-a)]
  · rw [min_eq_right j]; linarith [min_le_right a (1-a),le_abs_self (x-a)]

theorem window_shape {h v r x : ℝ} (hr : 0<r)
    (inside : x∈Icc (windowLeft (anchor h v) (windowWidth h r))
      (windowLeft (anchor h v) (windowWidth h r)+windowWidth h r)) :
    x∈Icc (0:ℝ) 1 ∧ anchoredWidth h v r≤11*edge x ∧ |x-anchor h v|≤(5/2)*windowWidth h r := by
  obtain ⟨up,small,_,wide⟩ := window_properties h hr
  obtain ⟨xi,xe,loc⟩ := in_window up small (anchor_in h v) inside
  exact ⟨xi,max_le (by linarith only [edge_lipschitz x (anchor h v),loc,xe,up])
    (by linarith only [wide,xe]),loc⟩

def localBoard (A : Board) (r x y : ℝ) := let h := liftInteraction (interaction A) r
  restore (A 1 1) h (h*x) (h*y)

theorem window_nearby (A : Board) {r x y : ℝ} (hr : 0<r) (reach : cycleDistance A≤r)
    (xpos : |x-anchor (interaction A) (pNum A)|≤(5/2)*windowWidth (interaction A) r)
    (ypos : |y-anchor (interaction A) (qNum A)|≤(5/2)*windowWidth (interaction A) r) :
    cube A (40*r) (localBoard A r x y) := by
  let h := interaction A; let H := liftInteraction h r
  obtain ⟨_,_,uw,_⟩ := window_properties h hr
  have drift : |H-h|=10*r := (lift_properties h hr).2
  have distance := distance_coordinates A
  have delta (v z : ℝ) (sz : |z-anchor h v|≤(5/2)*windowWidth h r)
      (near : intervalViolation h v≤2*cycleDistance A) : |H*z-v|≤15*r := by
    have ⟨al,ab⟩ := anchor_in h v
    have err := anchor_residual h v
    have id : H*z-v=H*(z-anchor h v)+(H-h)*anchor h v+(h*anchor h v-v) := by ring
    rw [id]; refine (abs_add_le ..).trans ?_
    have d1 := abs_add_le (H*(z-anchor h v)) ((H-h)*anchor h v)
    rw [abs_mul,abs_mul,abs_of_nonneg al,drift] at d1
    rw [err]
    have piece : |H| * |z-anchor h v|≤(5/2)*r := by
      nlinarith only [mul_le_mul_of_nonneg_left sz (abs_nonneg H),uw]
    nlinarith only [d1,piece,near,reach,mul_le_mul_of_nonneg_left ab hr.le,hr]
  have a := delta _ x xpos ((le_max_left _ _).trans_eq distance.symm)
  have b := delta _ y ypos ((le_max_right _ _).trans_eq distance.symm)
  have restoreA := restore_board A
  have compare : cube (restore (A 1 1) h (pNum A) (qNum A)) (40*r)
      (restore (A 1 1) H (H*x) (H*y)) := by
    intro i j
    obtain ⟨al,ab⟩ := abs_le.mp a; obtain ⟨bl,bb⟩ := abs_le.mp b
    have dt := abs_le.mp drift.le
    fin_cases i <;> fin_cases j <;> simp [restore,hr.le] <;> rw [abs_le] <;> constructor <;> linarith
  rw [restoreA] at compare; exact compare

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
