import MatrixGames.EquilibriumCertificates.BinaryEquilibriumGeometry

/-! # Explicit inversion of the two-coordinate small-success profile

Every term of the uncapped product is a monomial of degree at most four.
The simultaneous cap in the two coordinates contributes one square root. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Real Finset Set
noncomputable section

def width (H p r : ℝ) := if H=0 then 1 else max p (min 1 (r/H))
def profile (H p q ε r : ℝ) :=
  min 1 (ε/(r*width H p r))*min 1 (ε/(r*width H q r))

private def raw (H p ε r : ℝ) := max ε (max (p*r) (r^2/H))

private theorem fraction {a ε : ℝ} (ha : 0<a) (he : 0<ε) :
    min 1 (ε/a) = ε/max ε a := by
  rcases le_total ε a with u|u
  · rw [max_eq_right u,min_eq_right ((div_le_one ha).2 u)]
  · rw [max_eq_left u,min_eq_left ((one_le_div ha).2 u),div_self he.ne']

private theorem positive_width {H r : ℝ} (hH : 0≤H) (hr : 0<r) (p : ℝ) :
    0 < width H p r := by
  unfold width; split
  · norm_num
  · rename_i hn; exact lt_of_lt_of_le (lt_min zero_lt_one (div_pos hr (lt_of_le_of_ne hH (Ne.symm hn)))) (le_max_right _ _)

private theorem profile_test {H p q ε α r : ℝ} (hH : 0≤H) (he : 0<ε) (ha : 0<α) (hr : 0<r) :
    α ≤ profile H p q ε r ↔ max ε (r*width H p r)*max ε (r*width H q r) ≤ ε^2/α := by
  have x := mul_pos hr (positive_width hH hr p); have y := mul_pos hr (positive_width hH hr q)
  unfold profile; rw [fraction x he,fraction y he,div_mul_div_comm,le_div_iff₀ (mul_pos (lt_of_lt_of_le he (le_max_left ..)) (lt_of_lt_of_le he (le_max_left ..))),le_div_iff₀ ha]
  constructor <;> intro z <;> nlinarith only [z]

private theorem square_cutoff {ε α r : ℝ} (he : 0<ε) (ha : 0<α) (hl : α<1) (hr : 0≤r) :
    (max ε r)^2 ≤ ε^2/α ↔ r ≤ ε/sqrt α := by
  have sp := sqrt_pos.2 ha
  have sl : sqrt α ≤ 1 := by nlinarith [sq_sqrt ha.le]
  have er : ε ≤ ε/sqrt α := (le_div_iff₀ sp).2 (by nlinarith [mul_le_mul_of_nonneg_left sl he.le])
  rcases le_total ε r with e|e
  · rw [max_eq_right e,le_div_iff₀ ha,le_div_iff₀ sp]
    rw [show r^2*α=(r*sqrt α)^2 by rw [mul_pow,sq_sqrt ha.le]]
    exact sq_le_sq₀ (mul_nonneg hr sp.le) he.le
  · rw [max_eq_left e]
    constructor
    · exact fun _ => e.trans er
    · intro _; apply (le_div_iff₀ ha).2
      exact (mul_le_mul_of_nonneg_left hl.le (sq_nonneg ε)).trans_eq (mul_one _)

private theorem test_raw {H p q ε α r : ℝ} (hH : 0<H) (hp : p≤1) (hq : q≤1)
    (he : 0<ε) (ha : 0<α) (hl : α<1) (hr : 0<r) :
    α ≤ profile H p q ε r ↔ r ≤ ε/sqrt α ∨ raw H p ε r*raw H q ε r ≤ ε^2/α := by
  rw [profile_test hH.le he ha hr,←square_cutoff he ha hl hr.le]
  by_cases inside : r≤H
  · have wi (a : ℝ) : max ε (r*width H a r)=raw H a ε r := by
      unfold width raw
      rw [if_neg hH.ne',min_eq_right ((div_le_one hH).2 inside),mul_max_of_nonneg _ _ hr.le]
      congr 1; congr 1 <;> ring
    rw [wi,wi]
    have bound (a : ℝ) (al : a≤1) : raw H a ε r ≤ max ε r := by
      unfold raw
      apply max_le (le_max_left _ _)
      apply (max_le _ _).trans (le_max_right _ _)
      · nlinarith [mul_le_mul_of_nonneg_right al hr.le]
      · apply (div_le_iff₀ hH).2; nlinarith [mul_le_mul_of_nonneg_left inside hr.le]
    constructor
    · exact Or.inr
    · rintro (h|h)
      · exact (mul_le_mul (bound _ hp) (bound _ hq) (he.le.trans (le_max_left ..))
          (he.le.trans (le_max_left ..))).trans ((show max ε r * max ε r = (max ε r)^2 by ring).le.trans h)
      · exact h
  · have outside := le_of_not_ge inside
    have wi (a : ℝ) (al : a≤1) : width H a r=1 := by
      simp [width,hH.ne',min_eq_left ((one_le_div hH).2 outside),max_eq_right al]
    rw [wi p hp,wi q hq,mul_one,←sq]
    have bound (a : ℝ) : max ε r ≤ raw H a ε r := by
      apply max_le (le_max_left _ _)
      apply (le_max_of_le_right _); apply (le_max_of_le_right _)
      apply (le_div_iff₀ hH).2; nlinarith [mul_le_mul_of_nonneg_left outside hr.le]
    constructor
    · exact Or.inl
    · rintro (h|h)
      · exact h
      · rw [sq]; exact (mul_le_mul (bound p) (bound q) (he.le.trans (le_max_left ..))
            (he.le.trans (le_max_left ..))).trans h

/-- Coefficients in ascending order, including the threshold term. -/
def coeff (H p ε : ℝ) : Fin 3 → ℝ := ![ε,p,1/H]

private theorem raw_le {H p ε r b : ℝ} :
    raw H p ε r ≤ b ↔ ∀ i : Fin 3, coeff H p ε i*r^i.val ≤ b := by
  unfold raw; rw [max_le_iff,max_le_iff]
  constructor
  · rintro ⟨e,x,y⟩ i; fin_cases i <;> simp [coeff] <;> first | assumption | simpa [div_eq_inv_mul] using y
  · intro h
    have a := h 0; have b := h 1; have c := h 2
    simp [coeff] at a b c
    exact ⟨a,b,by simpa [div_eq_inv_mul] using c⟩

private theorem raw_attains (H p ε r : ℝ) :
    ∃ i : Fin 3, raw H p ε r = coeff H p ε i*r^i.val := by
  rcases le_total ε (max (p*r) (r^2/H)) with a|a
  · rw [raw,max_eq_right a]
    rcases le_total (p*r) (r^2/H) with b|b
    · exact ⟨2,by rw [max_eq_right b]; simp [coeff,div_eq_inv_mul]⟩
    · exact ⟨1,by simp [coeff,max_eq_left b]⟩
  · exact ⟨0,by simp [raw,coeff,max_eq_left a]⟩

private theorem coeff_nonneg {H p ε : ℝ} (hh : 0≤H) (hp : 0≤p) (he : 0≤ε) (i : Fin 3) :
    0≤coeff H p ε i := by fin_cases i <;> simp [coeff] <;> positivity

private theorem product_test {H p q ε r b : ℝ} (hh : 0≤H) (hq : 0≤q)
    (he : 0≤ε) (hr : 0≤r) :
    raw H p ε r * raw H q ε r ≤ b ↔
      ∀ i j : Fin 3, (coeff H p ε i * coeff H q ε j)*r^(i.val+j.val) ≤ b := by
  have ident (i j : Fin 3) : (coeff H p ε i * coeff H q ε j)*r^(i.val+j.val)=
      (coeff H p ε i*r^i.val)*(coeff H q ε j*r^j.val) := by rw [pow_add]; ring
  constructor
  · intro z i j; rw [ident]; apply le_trans _ z
    exact mul_le_mul ((raw_le.mp le_rfl) i) ((raw_le.mp le_rfl) j)
      (mul_nonneg (coeff_nonneg hh hq he j) (pow_nonneg hr _)) (he.trans (le_max_left ..))
  · intro z
    obtain ⟨i,a⟩ := raw_attains H p ε r
    obtain ⟨j,b⟩ := raw_attains H q ε r
    rw [a,b,←ident]; exact z i j

/-- The nonconstant, positive monomials in the expanded product. -/
def active (H p q ε : ℝ) : Finset (Fin 3 × Fin 3) :=
  univ.filter fun ij => 0 < ij.1.val+ij.2.val ∧ 0 < coeff H p ε ij.1 * coeff H q ε ij.2

def termRoot (H p q ε α : ℝ) (ij : Fin 3 × Fin 3) : ℝ :=
  ((ε^2/α)/(coeff H p ε ij.1*coeff H q ε ij.2))^((ij.1.val+ij.2.val:ℕ):ℝ)⁻¹

/-- A finite expression using roots of degrees one through four. -/
def quarticRoot (H p q ε α : ℝ) :=
  if h : (active H p q ε).Nonempty ∧ H≠0 then
    max (ε/sqrt α) ((active H p q ε).inf' h.1 (termRoot H p q ε α))
  else ε/sqrt α

private theorem term_iff {H p q ε α r : ℝ} (ha : 0<α) (hr : 0<r)
    (i j : Fin 3) (mem : (i,j)∈active H p q ε) :
    (coeff H p ε i * coeff H q ε j)*r^(i.val+j.val) ≤ ε^2/α ↔ r ≤ termRoot H p q ε α (i,j) := by
  obtain ⟨degree,co⟩ := (mem_filter.mp mem).2
  unfold termRoot
  rw [Real.le_rpow_inv_iff_of_pos hr.le (div_nonneg (div_nonneg (sq_nonneg _) ha.le) co.le)
    (Nat.cast_pos.mpr degree),Real.rpow_natCast,le_div_iff₀ co]
  rw [mul_comm (coeff H p ε i * coeff H q ε j)]

theorem profile_superlevel {H p q ε α r : ℝ} (hH : 0≤H) (hp : p∈Icc (0:ℝ) 1)
    (hq : q∈Icc (0:ℝ) 1) (he : 0<ε) (ha : 0<α) (hl : α<1) (hr : 0<r) :
    α ≤ profile H p q ε r ↔ r ≤ quarticRoot H p q ε α := by
  by_cases hz : H=0
  · rw [profile_test hH he ha hr]
    simpa [quarticRoot,hz,width,sq] using (square_cutoff he ha hl hr.le)
  · have pos := lt_of_le_of_ne hH (Ne.symm hz)
    have ne : (active H p q ε).Nonempty := by
      refine ⟨(2,2),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simp [coeff,hz]
    rw [quarticRoot,dif_pos ⟨ne,hz⟩,le_max_iff,test_raw pos hp.2 hq.2 he ha hl hr,
      product_test hH hq.1 he.le hr.le]
    apply or_congr_right
    constructor
    · intro h; apply Finset.le_inf'; rintro ⟨i,j⟩ mem
      exact (term_iff ha hr i j mem).mp (h i j)
    · intro h i j
      by_cases mem : (i,j)∈active H p q ε
      · exact (term_iff ha hr i j mem).mpr (h.trans (Finset.inf'_le _ mem))
      · have no : ¬(0 < i.val+j.val ∧ 0 < coeff H p ε i*coeff H q ε j) := fun h => mem (mem_filter.mpr ⟨mem_univ _,h⟩)
        rw [not_and_or,not_lt,not_lt] at no
        rcases no with degree|co
        · have i0 : i=0 := Fin.ext (by dsimp at degree ⊢; omega)
          have j0 : j=0 := Fin.ext (by dsimp at degree ⊢; omega)
          subst i; subst j; simp only [coeff,Matrix.cons_val_zero,Fin.val_zero,Nat.zero_add,pow_zero,mul_one]
          apply (le_div_iff₀ ha).2
          nlinarith [mul_le_mul_of_nonneg_left hl.le (sq_nonneg ε)]
        · apply le_trans (mul_nonpos_of_nonpos_of_nonneg co (pow_nonneg hr.le _))
          exact div_nonneg (sq_nonneg ε) ha.le

theorem quarticRoot_pos {H p q ε α : ℝ} (he : 0<ε) (ha : 0<α) : 0 < quarticRoot H p q ε α := by
  have small := div_pos he (sqrt_pos.mpr ha)
  unfold quarticRoot; split
  · exact small.trans_le (le_max_left _ _)
  · exact small

private theorem profile_continuous {H p q ε r : ℝ} (hH : 0≤H) (hr : 0<r) :
    ContinuousAt (profile H p q ε) r := by
  have widthc (x : ℝ) : Continuous (width H x) := by
    by_cases hz : H=0
    · subst H; have e : width 0 x = (fun _ : ℝ => (1:ℝ)) := by funext t; simp [width]
      rw [e]; exact continuous_const
    · unfold width; simp only [if_neg hz]
      fun_prop
  have f (x : ℝ) : ContinuousAt (fun s => min 1 (ε/(s*width H x s))) r :=
    continuousAt_const.min (continuousAt_const.div (continuousAt_id.mul (widthc x).continuousAt)
      (mul_pos hr (positive_width hH hr x)).ne')
  exact (f p).mul (f q)

theorem profile_at_quarticRoot {H p q ε α : ℝ} (hH : 0≤H) (hp : p∈Icc (0:ℝ) 1)
    (hq : q∈Icc (0:ℝ) 1) (he : 0<ε) (ha : 0<α) (hl : α<1) :
    profile H p q ε (quarticRoot H p q ε α)=α := by
  let R := quarticRoot H p q ε α
  have rp : 0<R := quarticRoot_pos he ha
  have last := profile_superlevel hH hp hq he ha hl rp
  apply le_antisymm _ (last.mpr le_rfl)
  apply le_of_tendsto ((profile_continuous (ε:=ε) (p:=p) (q:=q) hH rp).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi R)))
  filter_upwards [self_mem_nhdsWithin (a:=R) (s:=Ioi R)] with r hr
  exact (lt_of_not_ge fun h => (not_le.mpr hr) ((profile_superlevel hH hp hq he ha hl (rp.trans hr)).mp h)).le


end
end GameUniqueness.EquilibriumCertificates.BinaryGame
