import MatrixGames.EquilibriumCertificates.InteriorEquilibriumPacking

/-! # A finite rectangular packing in twice the smaller simplex dimension -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents.Interior
open MeasureTheory Set Real Function
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m s d J : ℕ}

def group {n s : ℕ} (f : Fin n→Fin s) (x : Fin n→ℝ) (i : Fin s) := ∑ k, if f k=i then x k else 0

theorem group_sum (f : Fin n→Fin s) (x : Fin n→ℝ) (h : Fin s→ℝ) :
    (∑ i, group f x i * h i) = ∑ j,x j*h (f j) := by
  unfold group
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem group_strategy (f : Fin n→Fin s) {x : Fin n→ℝ} (hx : IsStrategy x) : IsStrategy (group f x) := by
  refine ⟨fun i => Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hx.1]),?_⟩
  simpa [hx.2] using group_sum f x (fun _ => 1)

theorem replicated_good (f : Fin n→Fin s) (g : Fin m→Fin s) (fs : Surjective f) (gs : Surjective g)
    (B : Fin s→Fin s→ℝ) {p : Fin n→ℝ} {q : Fin m→ℝ} {ε : ℝ}
    (h : Good (fun i j => B (f i) (g j)) ε p q) : Good B ε (group f p) (group g q) := by
  let D := fun i j => B (f i) (g j)
  have row i : rowPay D q i = rowPay B (group g q) (f i) := by
    simpa [rowPay,D,mul_comm] using (group_sum g q (fun j => B (f i) j)).symm
  have col j : colPay D p j = colPay B (group f p) (g j) := (group_sum f p (fun i => B i (g j))).symm
  have base : baseline D p q=baseline B (group f p) (group g q) := by
    unfold baseline; simp_rw [row]; exact (group_sum ..).symm
  refine ⟨group_strategy f h.1,group_strategy g h.2.1,?_,?_⟩
  · intro i; obtain ⟨u,rfl⟩ := fs i; rw [←row,←base]; exact h.2.2.1 u
  · intro j; obtain ⟨v,rfl⟩ := gs j; rw [←col,←base]; exact h.2.2.2 v

def duplicate (n d : ℕ) (i : Fin n) : Fin (d+1) :=
  ⟨i.val%(d+1),Nat.mod_lt _ (by omega)⟩

theorem duplicate_surj (hn : d+1≤n) : Surjective (duplicate n d) := by
  intro i
  refine ⟨⟨i.val,i.isLt.trans_le hn⟩,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

abbrev Grid (d J : ℕ) := Fin d → Fin J

def scale (d J : ℕ) : ℝ := 2*(d+1:ℝ)^2*J

def raw (v : Grid d J) : Fin (d+1)→ℝ := Fin.cases
  (2*(d+1:ℝ)*J-(∑ i, (v i).val:ℝ)) (fun i => 2*(d+1:ℝ)*J+(v i).val)

def mass (v : Grid d J) (i : Fin (d+1)) := raw v i / scale d J

theorem scale_pos (hj : 0<J) : 0<scale d J := by
  unfold scale; positivity

private theorem raw_rich (v : Grid d J) (i : Fin (d+1)) :
    (d+1:ℝ)*J ≤ raw v i := by
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    show ((v i).val:ℝ)≤J by exact_mod_cast (v i).isLt.le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  refine Fin.cases (by change _ ≤ 2*(d+1:ℝ)*J-_; nlinarith) (fun j => ?_) i
  change _ ≤ 2*(d+1:ℝ)*J+(v j).val
  nlinarith [Nat.cast_nonneg (α:=ℝ) (v j).val,Nat.cast_nonneg (α:=ℝ) J,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) J)]

theorem mass_strategy (hj : 0<J) (v : Grid d J) : IsStrategy (mass v) := by
  refine ⟨fun i => div_nonneg ((by positivity : (0:ℝ)≤(d+1:ℝ)*J).trans (raw_rich v i))
    (scale_pos hj).le,?_⟩
  unfold mass
  rw [←Finset.sum_div,div_eq_one_iff_eq (scale_pos hj).ne',Fin.sum_univ_succ]
  simp [raw,scale,Finset.sum_add_distrib]; ring

theorem mass_rich (hj : 0<J) (v : Grid d J) (i : Fin (d+1)) :
    1≤(2*(d+1:ℝ))*mass v i := by
  unfold mass
  rw [mul_div_assoc',le_div_iff₀ (scale_pos hj),one_mul]
  have r := mul_le_mul_of_nonneg_left (raw_rich v i) (by positivity : 0≤2*(d+1:ℝ))
  apply le_trans _ r
  unfold scale; ring_nf; rfl

def height (d J : ℕ) (ε : ℝ) := 16*(d+1:ℝ)*ε*scale d J

def square (ε : ℝ) (v : Grid d J × Grid d J) := board (height d J ε) (mass v.1) (mass v.2)

private theorem one_label (he : 0<ε) (hj : 0<J) (u v : Grid d J) (x : Fin (d+1)→ℝ)
    (a : ∀ i, |height d J ε*(x i-mass u i)|≤(2*(d+1:ℝ))*(2*ε))
    (b : ∀ i, |height d J ε*(x i-mass v i)|≤(2*(d+1:ℝ))*(2*ε)) : u=v := by
  have compare (w z : Grid d J) (i : Fin d)
      (h₁ : |height d J ε*(x i.succ-mass w i.succ)|≤(2*(d+1:ℝ))*(2*ε))
      (h₂ : |height d J ε*(x i.succ-mass z i.succ)|≤(2*(d+1:ℝ))*(2*ε)) : (w i).val≤(z i).val := by
    apply le_of_not_gt; intro larger
    have gap : (1:ℝ) ≤ ((w i).val:ℝ)-(z i).val := by
      have := (show ((z i).val:ℝ)+1≤(w i).val by exact_mod_cast Nat.succ_le_of_lt larger); linarith
    have diff : height d J ε*(mass w i.succ-mass z i.succ)=
        16*(d+1:ℝ)*ε*((w i).val-(z i).val:ℝ) := by
      simp only [height,mass,raw,Fin.cases_succ]
      field_simp [(scale_pos (d:=d) hj).ne']; ring
    have bound : height d J ε*(mass w i.succ-mass z i.succ)≤8*(d+1:ℝ)*ε := by
      nlinarith only [(abs_le.mp h₂).2,(abs_le.mp h₁).1]
    rw [diff] at bound
    have pos : 0<(d+1:ℝ)*ε := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left gap pos.le,bound,pos]
  funext i
  exact Fin.ext (le_antisymm (compare u v i (a _) (b _)) (compare v u i (b _) (a _)))

theorem square_apart {ε : ℝ} (he : 0<ε) (hj : 0<J) (u v : Grid d J × Grid d J)
    {p q : Fin (d+1) → ℝ} (gu : Good (square ε u) ε p q) (gv : Good (square ε v) ε p q) : u=v := by
  have h (z : Grid d J × Grid d J) := location (H:=height d J ε) (p:=p) (q:=q) (ε:=ε)
    (mass_strategy hj z.1) (mass_strategy hj z.2) (by positivity) (mass_rich hj z.1) (mass_rich hj z.2)
  exact Prod.ext (one_label he hj _ _ p (h u gu).2 (h v gv).2)
    (one_label he hj _ _ q (h u gu).1 (h v gv).1)

theorem square_entries {ε : ℝ} (he : 0<ε) (hj : 0<J) (z : Grid d J × Grid d J)
    (i j : Fin (d+1)) : |square ε z i j| ≤ 2*height d J ε := by
  have Hpos : 0<height d J ε := by dsimp [height]; exact mul_pos (by positivity) (scale_pos hj)
  have bound (v : Grid d J) (a : Fin (d+1)) : mass v a ≤ 1 := by
    rw [←(mass_strategy hj v).2]; exact Finset.single_le_sum (fun i _ => (mass_strategy hj v).1 i) (Finset.mem_univ a)
  rw [square,board,abs_mul,abs_of_pos Hpos,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ Hpos.le
  apply abs_le.mpr
  split_ifs <;> constructor <;> linarith [(mass_strategy hj z.1).1 j,(mass_strategy hj z.2).1 i,bound z.1 j,bound z.2 i]

/-- The grid has two independent coordinates per ordinary type. Its cost
bound already applies to arbitrary rectangular matrices by exact duplication. -/
theorem zero_grid (hn : d+1≤n) (hm : d+1≤m) {ε δ : ℝ} (he : 0<ε) (hd : 0≤δ)
    (hd' : δ<1) (hj : 0<J) (many : 4 ≤ ((J:ℝ)^(2*d))*(1-δ)) :
    ENNReal.ofReal ((1-δ)/(8*(height d J ε)^2)) ≤ pointwise (0 : Fin n→Fin m→ℝ) 1 ε δ := by
  haveI : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hj
  let B (z : Grid d J × Grid d J) := fun i : Fin n => fun j : Fin m =>
    square ε z (duplicate n d i) (duplicate m d j)
  have hp : 0<height d J ε := mul_pos (by positivity) (scale_pos hj)
  have h := pointwise_packing (0 : Fin n→Fin m→ℝ) B hd hd' (d:=4*(height d J ε)^2)
    (by positivity) (by
      simpa only [Fintype.card_prod,Fintype.card_pi_const,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
        two_mul,pow_add] using many)
    (fun z i j => by
      change (square ε z (duplicate n d i) (duplicate m d j) - 0)^2 ≤ _
      rw [sub_zero]
      have hh := square_entries he hj z (duplicate n d i) (duplicate m d j)
      nlinarith only [sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2])
    (fun u v p q a b => square_apart he hj u v
      (replicated_good _ _ (duplicate_surj hn) (duplicate_surj hm) (square ε u) a)
      (replicated_good _ _ (duplicate_surj hn) (duplicate_surj hm) (square ε v) b))
  convert h using 2; ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents.Interior

