import MatrixGames.EquilibriumCertificates.EquilibriumCubeCover
import MatrixGames.EquilibriumCertificates.AdaptiveGaussianLikelihood

/-! # Two unknown payoffs on an anchor row

All ordinary rows share a third intercept. Bumping one ordinary row by a
constant leaves its two-column slope unchanged. Every approximate saddle
must then identify that row and estimate both anchor payoffs simultaneously.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch
open Real MeasureTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def channel (a : Cell n m) : Fin 3 := if a.1=0 then (if a.2=0 then 0 else 1) else 2

def reference (G : ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  if i=0 then (if j=0 then G else -G) else (if j=0 then -G else G)

def bump (s : Fin n) (h : ℝ) (a : Cell n m) := if a.1=s then h else 0

def planted (G h : ℝ) (z : Fin 3→ℝ) (s : Fin n) : Fin n→Fin m→ℝ :=
  shiftedBoard (shiftedBoard (reference G) channel z) id (bump s h)

def leftPay (G : ℝ) (z : Fin 3→ℝ) (w : ℝ) := G*(2*w-1)+w*z 0+(1-w)*z 1

def rightPay (G : ℝ) (z : Fin 3→ℝ) (w : ℝ) := -G*(2*w-1)+z 2

def colL (G h : ℝ) (z : Fin 3→ℝ) (u t : ℝ) := G*(2*u-1)+u*z 0+(1-u)*z 2+h*t
def colR (G h : ℝ) (z : Fin 3→ℝ) (u t : ℝ) := -G*(2*u-1)+u*z 1+(1-u)*z 2+h*t

private theorem sum_pair {k : ℕ} [NeZero k] {w : Fin k→ℝ} (hw : IsStrategy w) (a b : ℝ) :
    (∑ i, w i*(if i=0 then a else b))=w 0*a+(1-w 0)*b := by
  have each i : w i*(if i=0 then a else b) = w i*b+(if i=0 then w i*(a-b) else 0) := by split_ifs <;> ring
  simp_rw [each]; rw [Finset.sum_add_distrib,←Finset.sum_mul,hw.2]; simp; ring

theorem row_formula (G h : ℝ) (z : Fin 3→ℝ) (s : Fin n) {q : Fin m→ℝ} (hq : IsStrategy q) (i : Fin n) :
    rowPay (planted G h z s) q i = (if i=0 then leftPay G z (q 0) else rightPay G z (q 0))+
      if i=s then h else 0 := by
  have ent (j : Fin m) : planted G h z s i j = (if j=0 then (if i=0 then G+z 0 else -G+z 2)
      else (if i=0 then -G+z 1 else G+z 2))+(if i=s then h else 0) := by
    by_cases a : i=0 <;> by_cases b : j=0 <;> simp [planted,shiftedBoard,reference,channel,bump,a,b]
  unfold rowPay
  simp_rw [ent,add_mul,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,hq.2,mul_one]
  simp_rw [mul_comm (ite _ _ _) (q _)]
  rw [sum_pair hq]
  split_ifs <;> simp [leftPay,rightPay] <;> ring

theorem column_formula (G h : ℝ) (z : Fin 3→ℝ) (s : Fin n) {p : Fin n→ℝ} (hp : IsStrategy p) (j : Fin m) :
    colPay (planted G h z s) p j = (if j=0 then colL G h z (p 0) (p s) else colR G h z (p 0) (p s)) := by
  have ent i : planted G h z s i j = (if i=0 then (if j=0 then G+z 0 else -G+z 1)
      else (if j=0 then -G+z 2 else G+z 2))+(if i=s then h else 0) := by
    by_cases a : i=0 <;> by_cases b : j=0 <;> simp [planted,shiftedBoard,reference,channel,bump,a,b]
  unfold colPay
  simp_rw [ent,mul_add,Finset.sum_add_distrib]
  rw [sum_pair hp]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  split_ifs <;> simp [colL,colR] <;> ring

omit [NeZero m] in
theorem reference_budget (h : ℝ) (a : Cell n m) :
    (∑ s : {i : Fin n // i≠0}, (bump s.val h a)^2)≤h^2 := by
  classical
  by_cases zero : a.1=0
  · have none (s : {i : Fin n // i≠0}) : (0:Fin n)≠s.val := Ne.symm s.property
    simp [bump,zero,none,sq_nonneg]
  · let i : {i : Fin n // i≠0} := ⟨a.1,zero⟩
    have eq j : a.1=j.val ↔ j=i := by simp [i,Subtype.ext_iff,eq_comm]
    simp [bump,eq,i,ite_pow]


theorem row_baseline (G h : ℝ) (z : Fin 3→ℝ) (s : Fin n) {p : Fin n→ℝ} {q : Fin m→ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) :
    baseline (planted G h z s) p q = p 0*leftPay G z (q 0)+(1-p 0)*rightPay G z (q 0)+h*p s := by
  unfold baseline; simp_rw [row_formula G h z s hq,mul_add,Finset.sum_add_distrib]
  rw [sum_pair hp]
  simp [mul_ite,mul_comm]

theorem col_baseline (G h : ℝ) (z : Fin 3→ℝ) (s : Fin n) {p : Fin n→ℝ} {q : Fin m→ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) :
    baseline (planted G h z s) p q = q 0*colL G h z (p 0) (p s)+(1-q 0)*colR G h z (p 0) (p s) := by
  rw [baseline,expectedPay_comm]
  simp_rw [column_formula G h z s hp,mul_comm (ite _ _ _) (q _)]
  exact sum_pair hq _ _

theorem weighted_bound {u a b U : ℝ} (u0 : 0≤u) (u1 : u≤1) (aU : |a|≤U) (bU : |b|≤U) :
    |u*a+(1-u)*b|≤U := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg u0,abs_of_nonneg (sub_nonneg.mpr u1)]
  exact (add_le_add (mul_le_mul_of_nonneg_left aU u0) (mul_le_mul_of_nonneg_left bU
    (sub_nonneg.mpr u1))).trans_eq (by ring)

/-- Every approximate saddle lies in the interior on its two active types,
uniformly over the three bounded latent payoffs. -/
theorem interior_weights [Nontrivial (Fin m)] (G U ε : ℝ) (z : Fin 3→ℝ) (s : Fin n) (hs : s≠0)
    (he : 0<ε) (bd : ∀ j, |z j|≤U) (large : 100*(U+100*ε+ε)≤G)
    {p : Fin n→ℝ} {q : Fin m→ℝ} (good : Good (planted G (100*ε) z s) ε p q) :
    (2/5≤p 0 ∧ p 0≤3/5) ∧ (2/5≤q 0 ∧ q 0≤3/5) := by
  let h := 100*ε
  let V := baseline (planted G h z s) p q
  let u := p 0; let t := p s; let w := q 0
  have coord {k : ℕ} {a : Fin k→ℝ} (ha : IsStrategy a) (i : Fin k) : a i≤1 := by
    rw [←ha.2]; exact Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ _)
  have hp := good.1; have hq := good.2.1
  have t0 : 0≤t := hp.1 s; have t1 : t≤1 := coord hp _
  have hn : 0≤h := by dsimp [h]; positivity
  have e0 := weighted_bound (hq.1 0) (coord hq _) (bd 0) (bd 1)
  have c0 := weighted_bound (hp.1 0) (coord hp _) (bd 0) (bd 2)
  have c1 := weighted_bound (hp.1 0) (coord hp _) (bd 1) (bd 2)
  change |w*z 0+(1-w)*z 1|≤U at e0
  change |u*z 0+(1-u)*z 2|≤U at c0
  change |u*z 1+(1-u)*z 2|≤U at c1
  have u0 := (abs_nonneg _).trans (bd 0)
  have A := good.2.2.1 0; have B := good.2.2.1 s
  obtain ⟨j,hj⟩ := exists_ne (0:Fin m)
  have L := good.2.2.2 0; have R := good.2.2.2 j
  rw [row_formula _ _ _ _ hq,if_pos rfl,if_neg hs.symm,add_zero] at A
  rw [row_formula _ _ _ _ hq,if_neg hs,if_pos rfl] at B
  rw [column_formula _ _ _ _ hp,if_pos rfl] at L
  rw [column_formula _ _ _ _ hp,if_neg hj] at R
  change G*(2*w-1)+w*z 0+(1-w)*z 1-V ≤ ε at A
  change -G*(2*w-1)+z 2+h-V≤ε at B
  change V-(G*(2*u-1)+u*z 0+(1-u)*z 2+h*t)≤ε at L
  change V-(-G*(2*u-1)+u*z 1+(1-u)*z 2+h*t)≤ε at R
  have gp : 0<G := by linarith
  have ht := mul_le_of_le_one_right hn t1
  have ev : -U-h-ε≤V ∧ V≤U+h+ε := by
    constructor
    · linarith [(abs_le.mp e0).1,(abs_le.mp (bd 2)).1]
    · linarith [(abs_le.mp c0).2,(abs_le.mp c1).2]
  have close (x : ℝ) (m₁ : -2*(U+h+ε)≤G*(2*x-1)) (m₂ : G*(2*x-1)≤2*(U+h+ε)) :
      2/5≤x ∧ x≤3/5 := by
    change 100*(U+h+ε)≤G at large
    constructor
    · apply (le_of_mul_le_mul_left (a:=G) _ gp); nlinarith only [large,m₁,gp]
    · apply (le_of_mul_le_mul_left (a:=G) _ gp); nlinarith only [large,m₂,gp]
  refine ⟨close u ?_ ?_,close w ?_ ?_⟩ <;>
    linarith [(abs_le.mp e0).1,(abs_le.mp (bd 2)).1,(abs_le.mp c0).2,(abs_le.mp c1).2,ev.1,ev.2]

def slopeEstimate (G u : ℝ) := -2*G*(2*u-1)/u
def estimateL (G h u w : ℝ) := h-2*G*(2*w-1)+(1-w)*slopeEstimate G u
def estimateR (G h u w : ℝ) := h-2*G*(2*w-1)-w*slopeEstimate G u


private theorem close_mix {u x ε : ℝ} (he : 0<ε) (lo : 1/3≤u) (hi : u≤2/3)
    (a : (1-u)*x≤ε) (b : -u*x≤ε) : |x|≤3*ε := by
  apply abs_le.mpr
  constructor
  · by_contra! small
    have xneg : x<0 := by linarith
    nlinarith [mul_nonneg (show 0≤u-1/3 by linarith) (neg_nonneg.mpr xneg.le)]
  · by_contra! large
    have xpos : 0<x := by linarith
    nlinarith [mul_nonneg (show 0≤2/3-u by linarith) xpos.le]

/-- The selected row has mass at least one third. Both independent unknown
anchor payoffs, relative to the common intercept, are located in intervals
of radius twelve times the requested regret. -/
theorem recover [Nontrivial (Fin m)] (G U ε : ℝ) (z : Fin 3→ℝ) (s : Fin n) (hs : s≠0)
    (he : 0<ε) (bd : ∀ j, |z j|≤U) (large : 100*(U+100*ε+ε)≤G)
    {p : Fin n→ℝ} {q : Fin m→ℝ} (good : Good (planted G (100*ε) z s) ε p q) :
    1/3≤p s ∧ |z 0-z 2-estimateL G (100*ε) (p 0) (q 0)|≤12*ε ∧
      |z 1-z 2-estimateR G (100*ε) (p 0) (q 0)|≤12*ε := by
  classical
  let u := p 0; let w := q 0; let t := p s; let h := 100*ε
  let A := leftPay G z w; let B := rightPay G z w+h
  let L := colL G h z u t; let R := colR G h z u t
  obtain ⟨⟨ul,uu⟩,⟨wl,wu⟩⟩ := interior_weights G U ε z s hs he bd large good
  change 2/5≤u at ul; change u≤3/5 at uu; change 2/5≤w at wl; change w≤3/5 at wu
  have ht : 0≤1-u-t := by
    have sub : (∑ i∈({0,s}:Finset (Fin n)), p i)≤∑ i, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => good.1.1 i)
    simp [hs.symm,good.1.2] at sub; dsimp [u,t]; linarith
  let V := baseline (planted G h z s) p q
  have vr : V=u*A+(1-u)*B-h*(1-u-t) := by dsimp only [V]; rw [row_baseline _ _ _ _ good.1 good.2.1]; dsimp [u,A,B,w,h,t]; ring
  have vc : V=w*L+(1-w)*R := col_baseline G h z s good.1 good.2.1
  have eA := good.2.2.1 0; have eB := good.2.2.1 s
  rw [row_formula _ _ _ _ good.2.1,if_pos rfl,if_neg hs.symm,add_zero] at eA
  rw [row_formula _ _ _ _ good.2.1,if_neg hs,if_pos rfl] at eB
  change A-V≤ε at eA; change B-V≤ε at eB
  have more (v : ℝ) (hv : 0≤v) (v1 : v≤1) : v*A+(1-v)*B ≤ V+ε := by
    nlinarith only [mul_nonneg hv (show 0≤V+ε-A by linarith),
      mul_nonneg (sub_nonneg.mpr v1) (show 0≤V+ε-B by linarith)]
  have outside := more u (by linarith) (by linarith)
  have mass : 1/3≤t := by
    dsimp only [h] at vr
    have mulbd : ε*(100*(1-u-t))≤ε*1 := by nlinarith only [vr,outside]
    have bound := le_of_mul_le_mul_left mulbd he
    linarith
  have product := mul_nonneg (show 0≤h by dsimp [h]; linarith) ht
  have mix : |A-B|≤3*ε := close_mix he (by linarith) (by linarith)
    (by nlinarith only [vr,eA,product] : (1-u)*(A-B)≤ε) (by nlinarith only [vr,eB,product])
  obtain ⟨j,hj⟩ := exists_ne (0:Fin m)
  have l := good.2.2.2 0; have r := good.2.2.2 j
  rw [column_formula _ _ _ _ good.1,if_pos rfl] at l
  rw [column_formula _ _ _ _ good.1,if_neg hj] at r
  change V-L≤ε at l; change V-R≤ε at r
  have slope : |L-R|≤3*ε := close_mix he (by linarith) (by linarith)
    (by nlinarith only [vc,r] : (1-(1-w))*(L-R)≤ε) (by nlinarith only [vc,l])
  have sc : |z 0-z 1-slopeEstimate G u|≤9*ε := by
    have up : 0<u := by linarith
    have id : u*(z 0-z 1-slopeEstimate G u)=L-R := by
      dsimp [L,R,colL,colR,slopeEstimate]; field_simp; ring
    have x := slope; rw [←id,abs_mul,abs_of_pos up] at x
    nlinarith only [x,mul_nonneg (show 0≤u-1/3 by linarith) (abs_nonneg (z 0-z 1-slopeEstimate G u))]
  have id₁ : z 0-z 2-estimateL G h u w = (A-B)+(1-w)*(z 0-z 1-slopeEstimate G u) := by
    dsimp [A,B,leftPay,rightPay,estimateL]; ring
  have id₂ : z 1-z 2-estimateR G h u w = (A-B)+(-w)*(z 0-z 1-slopeEstimate G u) := by
    dsimp [A,B,leftPay,rightPay,estimateR]; ring
  refine ⟨mass,?_,?_⟩
  · rw [id₁]; apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (show 0≤1-w by linarith)]
    nlinarith only [mix,sc,mul_nonneg (show 0≤w by linarith) (abs_nonneg (z 0-z 1-slopeEstimate G u))]
  · rw [id₂]; apply (abs_add_le ..).trans
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤w by linarith)]
    nlinarith only [mix,sc,mul_nonneg (show 0≤1-w by linarith) (abs_nonneg (z 0-z 1-slopeEstimate G u))]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch

