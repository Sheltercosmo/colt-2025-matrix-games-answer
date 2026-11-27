import MatrixGames.EquilibriumCertificates.BinaryPackingWindow
import MatrixGames.EquilibriumCertificates.BinaryProfileCapacity
import MatrixGames.EquilibriumCertificates.RareSuccessPacking

/-! # A finite packing at each attainable mixed scale

The grid sizes are chosen separately in the two equilibrium coordinates.
A single report can be valid for at most one grid point. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Real Set CommonAnswer AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section

private def count (u z : ℝ) := ⌊u/z⌋₊+1
private def node (l u z : ℝ) (i : Fin (count u z)) := l+(i.val:ℝ)*z

private theorem node_in {l u z : ℝ} (up : 0≤u) (zp : 0<z) (i : Fin (count u z)) :
    node l u z i∈Icc l (l+u) := by
  have iup : i.val≤⌊u/z⌋₊ := Nat.le_of_lt_succ i.isLt
  have ineq := (le_div_iff₀ zp).mp ((Nat.cast_le.mpr iup).trans (Nat.floor_le (div_nonneg up zp.le)))
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) zp.le),add_le_add_left ineq _⟩

private theorem node_unique {l u z v : ℝ} (zp : 0<z) {i j : Fin (count u z)}
    (a : |v-node l u z i|≤(22/45)*z) (b : |v-node l u z j|≤(22/45)*z) : i=j := by
  have each (i j : Fin (count u z)) (a : |v-node l u z i|≤(22/45)*z)
      (b : |v-node l u z j|≤(22/45)*z) : i.val≤j.val := by
    by_contra! more
    have diff : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast more
    have ai := (abs_le.mp a).1; have bi := (abs_le.mp b).2
    unfold node at ai bi
    nlinarith only [ai,bi,mul_le_mul_of_nonneg_right diff zp.le,zp]
  exact Fin.ext (le_antisymm (each _ _ a b) (each _ _ b a))

private theorem packing_proxy {I : Type*} [Fintype I] [Nonempty I] (A : Board) (B : I→Board)
    {ε δ w : ℝ} {c : ℝ≥0} (hc : 0<c) (hd : 0≤δ) (hd' : δ<1) (wp : 0<w)
    (many : 4≤Fintype.card I*(1-δ)) (near : ∀ i, cube A w (B i))
    (apart : ∀ i j p q, Good (B i) ε p q → Good (B j) ε p q → i=j) :
    ENNReal.ofReal ((c:ℝ)*(1-δ)/(2*w^2)) ≤ pointwise A c ε δ := by
  let k := (sqrt (c:ℝ))⁻¹
  have sc : 0<sqrt (c:ℝ) := sqrt_pos.mpr (by exact_mod_cast hc)
  have kp : 0<k := inv_pos.mpr sc
  have ident (D : Board) : normalizedBoard D c=scaleBoard k D := by
    funext i j; simp [normalizedBoard,scaleBoard,k,div_eq_inv_mul]
  have rb (i : I) (a b : Fin 2) : ((scaleBoard k (B i)) a b - (scaleBoard k A) a b)^2 ≤ (k*w)^2 := by
    unfold scaleBoard; rw [←mul_sub]
    apply sq_le_sq'; all_goals nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp (near i a b)).1 kp.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (near i a b)).2 kp.le]
  have lower := RareEvents.pointwise_packing (scaleBoard k A) (fun i => scaleBoard k (B i)) hd hd'
    (d:=(k*w)^2) (by positivity) many rb
    (fun i j p q a b => apart i j p q ((good_scale kp _ ε _ _).mp a) ((good_scale kp _ ε _ _).mp b))
  rw [←pointwise_normalize A hc,ident,show ε/sqrt (c:ℝ)=k*ε by rw [div_eq_inv_mul]]
  refine le_trans (le_of_eq ?_) lower
  congr 1
  have sq := sq_sqrt c.coe_nonneg
  dsimp [k]; field_simp; nlinarith only [congrArg (fun t : ℝ => t*(1-δ)*w^2) sq]

theorem binary_packing (A : Board) {r ε α : ℝ} {c : ℝ≥0} (hr : 0<r) (he : 0<ε)
    (hc : 0<c) (ha : 0<α) (hl : α≤1) (reach : cycleDistance A≤r)
    (large : 8100 ≤ α*capacity A ε r) :
    ENNReal.ofReal ((c:ℝ)*α/(3200*r^2)) ≤ pointwise A c ε (1-α) := by
  let h := interaction A; let H := liftInteraction h r; let u := windowWidth h r
  obtain ⟨up,_,scale,_⟩ := window_properties h hr
  have Hpos : 0 < |H| := by rw [(lift_properties h hr).1]; linarith [abs_nonneg h]
  let P := anchoredWidth h (pNum A) r; let Q := anchoredWidth h (qNum A) r
  have wp (v : ℝ) : 0<anchoredWidth h v r := (movement_pos (abs_nonneg h) hr).trans_le (le_max_right ..)
  have pp : 0<P := wp _; have qp : 0<Q := wp _
  let step (X : ℝ) := 45*ε/(X*|H|)
  have zp (X : ℝ) (xp : 0<X) : 0<step X := div_pos (by positivity) (mul_pos xp Hpos)
  let lp := windowLeft (anchor h (pNum A)) u; let lq := windowLeft (anchor h (qNum A)) u
  let I := Fin (count u (step Q)) × Fin (count u (step P))
  haveI : Nonempty I := ⟨⟨⟨0,Nat.succ_pos _⟩,⟨0,Nat.succ_pos _⟩⟩⟩
  let bx (i : I) := node lp u (step Q) i.1; let by' (i : I) := node lq u (step P) i.2
  let B (i : I) := localBoard A r (bx i) (by' i)
  have xs (i : I) := window_shape (v:=pNum A) hr (node_in (l:=lp) up.le (zp _ qp) i.1)
  have ys (i : I) := window_shape (v:=qNum A) hr (node_in (l:=lq) up.le (zp _ pp) i.2)
  have near (i : I) : cube A (40*r) (B i) := window_nearby A hr reach (xs i).2.2 (ys i).2.2
  have valid (i : I) (p q : Fin 2→ℝ) (g : Good (B i) ε p q) :
      |p 0-bx i|≤(22/45)*step Q ∧ |q 0-by' i|≤(22/45)*step P := by
    have l := report_localization (A 1 1) H (bx i) (by' i) (xs i).1 (ys i).1 g
    have loc (a v X : ℝ) (xp : 0<X) (bound : edge a*|H| * |v|≤2*ε)
        (shape : X≤11*edge a) : |v|≤(22/45)*step X := by
      have ub := mul_le_mul_of_nonneg_right shape (mul_nonneg Hpos.le (abs_nonneg v))
      rw [show (22/45)*step X=22*ε/(X*|H|) by dsimp [step]; ring,le_div_iff₀ (mul_pos xp Hpos)]
      nlinarith only [ub,bound]
    exact ⟨loc _ _ _ qp l.2 (ys i).2.1,loc _ _ _ pp l.1 (xs i).2.1⟩
  have apart (i j : I) (p q : Fin 2→ℝ) (a : Good (B i) ε p q) (b : Good (B j) ε p q) : i=j :=
    Prod.ext (node_unique (zp _ qp) (valid i p q a).1 (valid j p q b).1)
      (node_unique (zp _ pp) (valid i p q a).2 (valid j p q b).2)
  have count_lower (X : ℝ) (xp : 0<X) : max 1 (r*X/ε) ≤ 45*count u (step X) := by
    have over : u/step X=r*X/(45*ε) := by
      change u/(45*ε/(X*|H|))=r*X/(45*ε)
      field_simp; nlinarith only [congrArg (fun y:ℝ => X*y) scale]
    have one : (1:ℝ) ≤ count u (step X) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have floorhi : u/step X < ((count u (step X)):ℝ) := by simpa [count] using Nat.lt_floor_add_one (u/step X)
    rw [over] at floorhi
    apply max_le (by linarith only [one]) _
    apply (div_le_iff₀ he).2
    have b := (div_lt_iff₀ (by positivity : 0<45*ε)).mp floorhi
    linarith only [b]
  have many : 4≤Fintype.card I*(1-(1-α)) := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sub_sub_cancel]
    have u1 := count_lower P pp; have u2 := count_lower Q qp
    have cc := mul_le_mul u1 u2 ((by linarith [le_max_left (1:ℝ) (r*Q/ε)]) : 0≤max 1 (r*Q/ε))
      (by positivity : 0≤45*(count u (step P):ℝ))
    change 8100≤α*(max 1 (r*P/ε)*max 1 (r*Q/ε)) at large
    nlinarith only [large,mul_le_mul_of_nonneg_left cc ha.le]
  have lower := packing_proxy A B hc (by linarith : 0≤1-α) (by linarith : 1-α<1)
    (show 0<40*r by positivity) many near apart
  refine le_trans (le_of_eq ?_) lower; congr 1; ring

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
