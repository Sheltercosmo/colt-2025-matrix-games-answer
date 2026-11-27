import MatrixGames.EquilibriumCertificates.BinaryCycleDistance

/-! # Localization of nearby mixed saddles and valid reports

The movement of either equilibrium coordinate is controlled by the ratio
of the payoff radius to the original interaction. Conversely, an approximate
equilibrium of a specified interior game must localize both coordinates at
a precision determined by the opposite equilibrium weight. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Real Set CommonAnswer
noncomputable section

def movement (H r : ℝ) := if H=0 then 1 else min 1 (r/H)

def anchoredWidth (h v r : ℝ) := max (edge (anchor h v)) (movement |h| r)

theorem movement_pos {H r : ℝ} (hh : 0≤H) (hr : 0<r) : 0 < movement H r := by
  unfold movement; split
  · norm_num
  · rename_i h; exact lt_min zero_lt_one (div_pos hr (lt_of_le_of_ne hh (Ne.symm h)))

theorem movement_le_one (H r : ℝ) : movement H r ≤ 1 := by
  unfold movement; split <;> first | rfl | exact min_le_left _ _

private theorem clip_contraction {x : ℝ} (hx : x∈Icc 0 1) (z : ℝ) : |x-clip z|≤|x-z| := by
  have ⟨xl,xh⟩ := hx
  rcases le_total z 0 with zl|zl
  · simp only [clip,min_eq_right (show z≤1 by linarith),max_eq_left zl,sub_zero,abs_of_nonneg xl,
      abs_of_nonneg (show 0≤x-z by linarith)]; linarith
  · rcases le_total z 1 with zh|zh
    · simp [clip,min_eq_right zh,max_eq_right zl]
    · simp only [clip,min_eq_left zh,max_eq_right zero_le_one,abs_of_nonpos (show x-1≤0 by linarith),
        abs_of_nonpos (show x-z≤0 by linarith)]; linarith

private theorem anchor_localization {h v r x : ℝ} (hx : x∈Icc 0 1) (err : |h*x-v|≤6*r) :
    |x-anchor h v| ≤ 6*movement |h| r := by
  have ⟨xl,xh⟩ := hx
  have ⟨al,ah⟩ := anchor_in h v
  have unit : |x-anchor h v| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases hz : h=0
  · subst h; simpa [movement] using unit.trans (by norm_num : (1:ℝ)≤6)
  · have hp := abs_pos.mpr hz
    rw [movement,if_neg hp.ne']
    rcases le_total 1 (r/|h|) with large|small
    · rw [min_eq_left large,mul_one]; linarith
    · rw [min_eq_right small,anchor,if_neg hz]
      apply (clip_contraction hx _).trans
      rw [show 6*(r/|h|)=6*r/|h| by ring,le_div_iff₀ hp,←abs_mul]
      have e : (x-v/h)*h=h*x-v := by field_simp; ring
      rw [e]; exact err

theorem coordinate_bounds {A B : Board} {r : ℝ} (inside : cube A r B) :
    |interaction B-interaction A|≤4*r ∧ |pNum B-pNum A|≤2*r ∧ |qNum B-qNum A|≤2*r := by
  obtain ⟨a,b⟩ := abs_le.mp (inside 0 0); obtain ⟨c,d⟩ := abs_le.mp (inside 0 1)
  obtain ⟨e,f⟩ := abs_le.mp (inside 1 0); obtain ⟨g,h⟩ := abs_le.mp (inside 1 1)
  unfold interaction pNum qNum
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem mixed_parameters {A : Board} (m : mixed A) :
    interaction A≠0 ∧ pNum A/interaction A∈Icc (0:ℝ) 1 ∧ qNum A/interaction A∈Icc (0:ℝ) 1 := by
  rcases m with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · have z := a.trans b
    exact ⟨z.ne',⟨div_nonneg a.le z.le,(div_le_one z).2 b.le⟩,
      div_nonneg c.le z.le,(div_le_one z).2 d.le⟩
  · have z := a.trans b
    exact ⟨z.ne,⟨(le_div_iff_of_neg z).2 (by linarith),(div_le_iff_of_neg z).2 (by linarith)⟩,
      (le_div_iff_of_neg z).2 (by linarith),(div_le_iff_of_neg z).2 (by linarith)⟩

theorem mixed_localization {A B : Board} {r : ℝ} (m : mixed B) (inside : cube A r B) :
    |pNum B/interaction B-anchor (interaction A) (pNum A)|≤6*movement |interaction A| r ∧
    |qNum B/interaction B-anchor (interaction A) (qNum A)|≤6*movement |interaction A| r := by
  obtain ⟨hn,p,q⟩ := mixed_parameters m
  obtain ⟨ih,ip,iq⟩ := coordinate_bounds inside
  have rh := (abs_nonneg _).trans (inside 0 0)
  have loc (x v w : ℝ) (wx : x∈Icc 0 1) (xid : interaction B*x=w) (vw : |w-v|≤2*r) :
      |x-anchor (interaction A) v| ≤ 6*movement |interaction A| r := by
    apply anchor_localization wx
    rw [show interaction A*x-v=(interaction A-interaction B)*x+(w-v) by linarith [xid]]
    refine (abs_add_le ..).trans ?_; rw [abs_mul,abs_sub_comm (interaction A),abs_of_nonneg wx.1]
    nlinarith only [vw,ih,mul_le_mul_of_nonneg_left wx.2 (abs_nonneg (interaction B-interaction A))]
  exact ⟨loc _ _ _ p (mul_div_cancel₀ _ hn) ip,loc _ _ _ q (mul_div_cancel₀ _ hn) iq⟩

theorem effective_height {A B : Board} {r : ℝ} (hr : 0<r) (inside : cube A r B) :
    |interaction B| * movement |interaction A| r ≤ 5*r := by
  have ih := (coordinate_bounds inside).1
  have hb : |interaction B| ≤ |interaction A|+4*r := by
    have t := abs_add_le (interaction B-interaction A) (interaction A)
    rw [sub_add_cancel] at t; linarith
  have u := movement_le_one |interaction A| r
  have pos := movement_pos (abs_nonneg (interaction A)) hr
  have h : |interaction A| * movement |interaction A| r ≤ r := by
    by_cases z : interaction A=0
    · simpa [z] using hr.le
    · have ap := abs_pos.mpr z
      have w : movement |interaction A| r ≤ r/|interaction A| := by
        simp [movement,ap.ne']
      have := (le_div_iff₀ ap).mp w; linarith only [this,mul_comm |interaction A| (movement |interaction A| r)]
  nlinarith only [h,mul_le_mul_of_nonneg_right hb pos.le,mul_le_mul_of_nonneg_left u hr.le]

/-- A valid report localizes both coordinates at rates determined by the
opposite equilibrium coordinate, with no assumption on the sign of h. -/
theorem report_localization (v h x y : ℝ) (hx : x∈Icc 0 1) (hy : y∈Icc 0 1)
    {ε : ℝ} {p q : Fin 2→ℝ} (g : Good (restore v h (h*x) (h*y)) ε p q) :
    edge x*|h| * |q 0-y|≤2*ε ∧ edge y*|h| * |p 0-x|≤2*ε := by
  obtain ⟨pm,pl,ph⟩ := strategy_coordinates g.1
  obtain ⟨qm,ql,qh⟩ := strategy_coordinates g.2.1
  rw [pm,qm] at g
  obtain ⟨i,j,k⟩ := numbers v h (h*x) (h*y)
  obtain ⟨a,b,c,d⟩ := (valid_iff pl ph ql qh).mp g
  simp only [i,j,k] at a b c d
  let z := h*(p 0-x); let t := h*(q 0-y)
  have id : (p 0-x)*t=(q 0-y)*z := by dsimp [z,t]; ring
  have a' : (1-p 0)*t≤ε := by dsimp [t]; nlinarith only [a]
  have b' : -p 0*t≤ε := by dsimp [t]; nlinarith only [b]
  have c' : -(1-q 0)*z≤ε := by dsimp [z]; nlinarith only [c]
  have d' : q 0*z≤ε := by dsimp [z]; nlinarith only [d]
  have shift : (p 0-x)*t≤ε := by
    rw [id]; nlinarith only [mul_le_mul_of_nonneg_left c' hy.1,mul_le_mul_of_nonneg_left d' (sub_nonneg.mpr hy.2)]
  have rev : -(q 0-y)*z≤ε := by
    nlinarith only [id,mul_le_mul_of_nonneg_left a' hx.1,mul_le_mul_of_nonneg_left b' (sub_nonneg.mpr hx.2)]
  have bound (a t : ℝ) (r : (1-a)*t≤2*ε) (s : -a*t≤2*ε) : edge a*|t|≤2*ε := by
    rcases le_total t 0 with l|l
    · rw [abs_of_nonpos l,edge]
      nlinarith only [s,mul_le_mul_of_nonneg_right (min_le_left a (1-a)) (neg_nonneg.mpr l)]
    · rw [abs_of_nonneg l]
      exact (mul_le_mul_of_nonneg_right (min_le_right ..) l).trans r
  have pb := bound x t (by linarith only [a',shift]) (by linarith only [b',shift])
  have qb := bound y (-z) (by linarith only [c',rev]) (by linarith only [d',rev])
  rw [abs_neg] at qb
  simpa only [t,z,abs_mul,mul_assoc] using And.intro pb qb

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
