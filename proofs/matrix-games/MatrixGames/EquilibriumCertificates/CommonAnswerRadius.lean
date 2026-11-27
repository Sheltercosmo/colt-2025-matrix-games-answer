import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem

/-! # Largest entrywise perturbation certified by a common answer

The worst perturbation for a fixed unilateral contrast is the corner whose
signs agree with its coefficients. This describes the full set of common
answers by explicit closed inequalities, including pure strategies. -/

namespace GameUniqueness.EquilibriumCertificates.CommonAnswer
open AdaptiveExperiment BlockContrast _root_.EquilibriumCertificates Set
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}

def cube (A : Fin n → Fin m → ℝ) (r : ℝ) (B : Fin n → Fin m → ℝ) :=
  ∀ i j, |B i j-A i j|≤r

def protects (A : Fin n → Fin m → ℝ) (ε r : ℝ) (x : Answer n m) :=
  ∀ B, cube A r B → Good B ε x.1 x.2

private theorem cube_halfspace (A : Fin n → Fin m → ℝ) (D : Cell n m → ℝ)
    {r : ℝ} (hr : 0≤r) (e : ℝ) :
    (∀ B, cube A r B → deviationGain D (Function.uncurry B)≤e) ↔
      deviationGain D (Function.uncurry A)+r*totalWeight D≤e := by
  let B := fun i j => A i j + (if 0≤D (i,j) then r else -r)
  have corner : cube A r B := by
    intro i j
    by_cases he : 0≤D (i,j) <;> simp [B,he,abs_of_nonneg hr]
  have contrib (i : Cell n m) : D i * B i.1 i.2=D i*A i.1 i.2+r*|D i| := by
    by_cases hi : 0≤D i
    · simp only [B,Prod.mk.eta,if_pos hi,abs_of_nonneg hi]; ring
    · simp only [B,Prod.mk.eta,if_neg hi,abs_of_neg (lt_of_not_ge hi)]; ring
  constructor
  · intro h
    have g := h B corner
    change (∑ i, D i * B i.1 i.2) ≤ e at g
    change (∑ i, D i * A i.1 i.2)+r*(∑ i, |D i|) ≤ e
    simpa only [contrib,Finset.sum_add_distrib,←Finset.mul_sum] using g
  · intro h B hb
    apply le_trans _ h
    unfold deviationGain totalWeight
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change D i * B i.1 i.2 ≤ D i * A i.1 i.2 + r*|D i|
    have eq : D i * B i.1 i.2 = D i * A i.1 i.2 + D i*(B i.1 i.2-A i.1 i.2) := by ring
    rw [eq,add_le_add_iff_left,mul_comm r]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i.1 i.2) (abs_nonneg (D i))

theorem protects_iff (A : Fin n → Fin m → ℝ) (ε : ℝ) {r : ℝ} (hr : 0≤r) (x : Answer n m) :
    protects A ε r x ↔ IsStrategy x.1 ∧ IsStrategy x.2 ∧
      (∀ i, r*(2*(1-x.1 i))≤rowSlack A ε x.1 x.2 i) ∧
      (∀ j, r*(2*(1-x.2 j))≤colSlack A ε x.1 x.2 j) := by
  have center : cube A r A := by intro i j; simpa using hr
  constructor
  · intro h
    obtain ⟨hp,hq,_,_⟩ := h A center
    refine ⟨hp,hq,?_,?_⟩
    · intro i
      have hh := (cube_halfspace A (rowDeviation x.1 x.2 i) hr ε).mp
        (fun B hb => (rowDeviation_gain _ _ _ _).trans_le ((h B hb).2.2.1 i))
      rw [rowDeviation_gain,show totalWeight (rowDeviation x.1 x.2 i)=_ from rowDeviation_l1 hp hq i] at hh
      unfold rowSlack
      linarith
    · intro j
      have hh := (cube_halfspace A (colDeviation x.1 x.2 j) hr ε).mp
        (fun B hb => (colDeviation_gain _ _ _ _).trans_le ((h B hb).2.2.2 j))
      rw [colDeviation_gain,show totalWeight (colDeviation x.1 x.2 j)=_ from colDeviation_l1 hp hq j] at hh
      unfold colSlack
      linarith
  · rintro ⟨hp,hq,rwgt,cwgt⟩ B hb
    refine ⟨hp,hq,?_,?_⟩
    · intro i
      rw [←rowDeviation_gain]
      apply (cube_halfspace A _ hr ε).mpr _ B hb
      rw [rowDeviation_gain,show totalWeight (rowDeviation x.1 x.2 i)=_ from rowDeviation_l1 hp hq i]
      have hh := rwgt i
      unfold rowSlack at hh
      linarith
    · intro j
      rw [←colDeviation_gain]
      apply (cube_halfspace A _ hr ε).mpr _ B hb
      rw [colDeviation_gain,show totalWeight (colDeviation x.1 x.2 j)=_ from colDeviation_l1 hp hq j]
      have hh := cwgt j
      unfold colSlack at hh
      linarith

def radii (A : Fin n → Fin m → ℝ) (ε : ℝ) : Set ℝ := {r | 0≤r ∧ ∃ x, protects A ε r x}
def radius (A : Fin n → Fin m → ℝ) (ε : ℝ) := sSup (radii A ε)

theorem saddle_radius [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0<ε) :
    ε/2∈radii A ε := by
  let x := selectedStrict A he
  have hp := (Selector.optimal A).1
  have hq := (Selector.optimal A).2
  refine ⟨by positivity,⟨x.p,x.q⟩,(protects_iff _ _ (by positivity) _).mpr
    ⟨x.rowStrategy,x.colStrategy,?_,?_⟩⟩
  · intro i
    change ε/2*(2*(1-Selector.p A i)) ≤ ε+baseline A (Selector.p A) (Selector.q A)-rowPay A (Selector.q A) i
    rw [saddle_baseline hp hq]
    nlinarith [hq.2 i,mul_nonneg he.le (hp.1.1 i)]
  · intro j
    change ε/2*(2*(1-Selector.q A j)) ≤ ε-baseline A (Selector.p A) (Selector.q A)+colPay A (Selector.p A) j
    rw [saddle_baseline hp hq]
    nlinarith [hp.2 j,mul_nonneg he.le (hq.1.1 j)]

def boardBound (A : Fin n → Fin m → ℝ) : ℝ := ∑ z : Cell n m, |A z.1 z.2|

theorem bound_radius [Nontrivial (Fin n)] (A : Fin n → Fin m → ℝ) {ε r : ℝ} (he : 0≤ε)
    (hr : r∈radii A ε) : r ≤ ε+boardBound A := by
  obtain ⟨non,x,hx⟩ := hr
  obtain ⟨hp,hq,_,_⟩ := (protects_iff _ _ non _).mp hx
  obtain ⟨i,hi⟩ : ∃ i, x.1 i≤1/2 := by
    by_contra! all
    obtain ⟨u,v,ne⟩ := exists_pair_ne (Fin n)
    exact ne (heavy_unique hp (all u) (all v))
  let D := rowDeviation x.1 x.2 i
  have cd : 1≤totalWeight D := by
    change 1≤∑ z, |rowDeviation x.1 x.2 i z|
    rw [rowDeviation_l1 hp hq i]
    linarith
  have lower : -boardBound A*totalWeight D≤deviationGain D (Function.uncurry A) := by
    unfold deviationGain totalWeight
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    have bd : |A z.1 z.2| ≤ boardBound A := Finset.single_le_sum (fun i _ => abs_nonneg (A i.1 i.2)) (Finset.mem_univ z)
    have g := (mul_le_mul_of_nonneg_left bd (abs_nonneg (D z)))
    have m := neg_abs_le (D z*A z.1 z.2)
    rw [abs_mul] at m
    change _ ≤ D z*A z.1 z.2
    linarith
  have upper := (cube_halfspace A D non ε).mp
    (fun B hb => (rowDeviation_gain _ _ _ _).trans_le ((hx B hb).2.2.1 i))
  by_contra! far
  have v : 0≤r-boardBound A := by linarith
  nlinarith [mul_nonneg v (sub_nonneg.mpr cd)]

theorem radii_compact [Nontrivial (Fin n)] (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0≤ε) :
    IsCompact (radii A ε) := by
  let X := Icc 0 (ε+boardBound A) ×ˢ (stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin m))
  let F := {z : ℝ × Answer n m |
    (∀ i, z.1*(2*(1-z.2.1 i)) ≤ rowSlack A ε z.2.1 z.2.2 i) ∧
    (∀ j, z.1*(2*(1-z.2.2 j)) ≤ colSlack A ε z.2.1 z.2.2 j)}
  have fx : IsClosed F := by
    unfold F
    simp only [setOf_and,setOf_forall]
    apply IsClosed.inter <;> apply isClosed_iInter <;> intro i <;>
      apply isClosed_le <;> dsimp only [rowSlack,colSlack,baseline,rowPay,colPay] <;> fun_prop
  have eq : radii A ε = Prod.fst '' (X ∩ F) := by
    ext r
    constructor
    · rintro ⟨hr,x,v⟩
      obtain ⟨hp,hq,ri,ci⟩ := (protects_iff _ _ hr _).mp v
      refine ⟨(r,x),⟨⟨⟨hr,bound_radius A he ⟨hr,x,v⟩⟩,hp,hq⟩,ri,ci⟩,rfl⟩
    · rintro ⟨⟨r,x⟩,⟨⟨⟨hr,_⟩,hp,hq⟩,ri,ci⟩,rfl⟩
      exact ⟨hr,x,(protects_iff _ _ hr _).mpr ⟨hp,hq,ri,ci⟩⟩
  rw [eq]
  exact ((isCompact_Icc.prod ((isCompact_stdSimplex (Fin n)).prod
    (isCompact_stdSimplex (Fin m)))).inter_right fx).image continuous_fst

theorem radius_attained [Nontrivial (Fin n)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0<ε) :
    radius A ε∈radii A ε :=
  (radii_compact A he.le).sSup_mem ⟨_,saddle_radius A he⟩

theorem saddle_le_radius [Nontrivial (Fin n)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0<ε) : ε/2 ≤ radius A ε :=
  le_csSup ⟨_,fun _ h => bound_radius A he.le h⟩ (saddle_radius A he)

theorem radius_shift [Nontrivial (Fin n)] [NeZero n] [NeZero m]
    (A B : Fin n → Fin m → ℝ) {ε s : ℝ} (he : 0<ε) (hs : cube A s B) :
    |radius A ε-radius B ε| ≤ s := by
  have R (D E : Fin n → Fin m → ℝ) (H : cube D s E) : radius D ε-radius E ε ≤ s := by
    by_cases pos : 0 ≤ radius D ε - s
    · obtain ⟨_,x,hx⟩ := radius_attained D he
      have inc : radius D ε-s ∈ radii E ε := by
        refine ⟨pos,x,fun F hf => hx F (fun i j => ?_)⟩
        exact (abs_sub_le (F i j) (E i j) (D i j)).trans
          (by linarith [hf i j,H i j])
      have := le_csSup (s:=radii E ε) ⟨_,fun _ h => bound_radius E he.le h⟩ inc
      change radius D ε-s ≤radius E ε at this
      linarith
    · have hh := (radius_attained E he).1
      linarith
  have rev : cube B s A := fun i j => (abs_sub_comm (A i j) (B i j)).trans_le (hs i j)
  exact abs_le.mpr ⟨by linarith [R B A rev],R A B hs⟩

private def sideMass {I : Type*} [Fintype I] (w s : I → ℝ) : ℝ :=
  ∑ i, if w i<1 then (1-w i)^2/(s i)^2 else 0

private theorem sideMass_nonneg {I : Type*} [Fintype I] (w s : I → ℝ) : 0≤sideMass w s := by
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

private theorem single_ratio {I : Type*} [Fintype I] (w s : I → ℝ) {i : I} (hi : w i<1) :
    ((1-w i)/s i)^2≤sideMass w s := by
  rw [div_pow]
  let f (j : I) := if w j<1 then (1-w j)^2/(s j)^2 else 0
  have fn j : 0≤f j := by dsimp [f]; split <;> positivity
  simpa only [f,if_pos hi,sideMass] using Finset.single_le_sum (fun j _ => fn j) (Finset.mem_univ i)

private theorem side_margin {I : Type*} [Fintype I] (w s : I → ℝ) {M : ℝ}
    (pM : 0<M) (hM : sideMass w s≤M) (pos : ∀ i, w i<1 → 0<s i)
    (non : ∀ i, 0≤s i) (i : I) : (1/(2*Real.sqrt M)) * (2*(1-w i)) ≤ s i := by
  have sp := Real.sqrt_pos.mpr pM
  by_cases hi : w i<1
  · have b := Real.le_sqrt_of_sq_le ((single_ratio w s hi).trans hM)
    have h' := (div_le_iff₀ (pos i hi)).mp b
    have eq : (1/(2*Real.sqrt M))*(2*(1-w i))=(1-w i)/Real.sqrt M := by ring
    rw [eq]
    apply (div_le_iff₀ sp).mpr
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (non i)

theorem radius_precision [Nontrivial (Fin n)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0<ε) (x : StrictAnswer A ε) (η : ℝ) :
    ENNReal.ofReal (η^2/(4*(radius A ε)^2)) ≤ precision η x := by
  let M := NamedFamily.marginMass x
  let rs := rowSlack A ε x.p x.q
  let cs := colSlack A ε x.p x.q
  have rm : sideMass x.p rs≤M := le_add_of_nonneg_right (sideMass_nonneg x.q cs)
  have cm : sideMass x.q cs≤M := le_add_of_nonneg_left (sideMass_nonneg x.p rs)
  obtain ⟨i,hi⟩ : ∃ i, x.p i≤1/2 := by
    by_contra! all
    obtain ⟨u,v,ne⟩ := exists_pair_ne (Fin n)
    exact ne (heavy_unique x.rowStrategy (all u) (all v))
  have li : x.p i<1 := by linarith
  have slack : 0<rs i := x.rowStrict i li
  have pM : 0<M := (sq_pos_of_pos (div_pos (sub_pos.mpr li) slack)).trans_le
    ((single_ratio x.p rs li).trans rm)
  have good := strict_good x he.le
  have nonr (j : Fin n) : 0≤rs j := by dsimp [rs,rowSlack]; linarith [good.2.2.1 j]
  have nonc (j : Fin m) : 0≤cs j := by dsimp [cs,colSlack]; linarith [good.2.2.2 j]
  have sM := Real.sqrt_pos.mpr pM
  have feasible : 1/(2*Real.sqrt M)∈radii A ε := by
    refine ⟨by positivity,⟨x.p,x.q⟩,(protects_iff _ _ (by positivity) _).mpr
      ⟨x.rowStrategy,x.colStrategy,side_margin x.p rs pM rm x.rowStrict nonr,
        side_margin x.q cs pM cm x.colStrict nonc⟩⟩
  have lo : 1/(2*Real.sqrt M) ≤ radius A ε := le_csSup ⟨_,fun _ h => bound_radius A he.le h⟩ feasible
  have sr := (div_le_iff₀ (show 0<2*Real.sqrt M by positivity)).mp lo
  have radpos : 0<radius A ε := (show 0<1/(2*Real.sqrt M) by positivity).trans_le lo
  have sq := pow_le_pow_left₀ zero_le_one sr 2
  rw [mul_pow,mul_pow,Real.sq_sqrt pM.le] at sq
  apply ENNReal.ofReal_le_ofReal
  change η^2/(4*(radius A ε)^2) ≤η^2*M
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg η) (show 0≤4*(radius A ε)^2*M-1 by nlinarith [sq])]

private theorem support_positive {I : Type*} [Fintype I] {p : I → ℝ} (hp : IsStrategy p) :
    1≤(support p).card := by
  apply Finset.card_pos.mpr
  by_contra! empty
  have hp0 (i : I) : p i=0 := by
    apply le_antisymm _ (hp.1 i)
    by_contra! pos
    exact empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩⟩
  have hh := hp.2
  simp [hp0] at hh

/-- The cost lower bound from the largest common-answer cube, with its
constant inherited from the operational extraction theorem. -/
theorem pointwise_radius_lower [Nontrivial (Fin n)] [Nontrivial (Fin m)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) {ε δ : ℝ}
    (he : 0<ε) (hδ : 0<δ) (small : δ≤1/10) :
    1+ENNReal.ofReal (Real.log (1/δ))*ENNReal.ofReal ((c:ℝ)/(4*(radius A ε)^2)) ≤
      ENNReal.ofReal extractionConstant * pointwise A c ε δ := by
  apply le_trans _ (pointwise_envelope_lower A hc he hδ small)
  apply le_iInf
  intro x
  have cost := radius_precision A he x (Real.sqrt c)
  rw [Real.sq_sqrt c.coe_nonneg] at cost
  apply add_le_add _ (mul_le_mul_left' cost _)
  have a := support_positive x.rowStrategy
  have hp : 1≤m*(support x.p).card := (Nat.mul_le_mul (NeZero.pos m) a : 1*1≤_).trans_eq rfl
  have fp : 1≤footprint x := by
    simpa only [footprint,Fintype.card_fin] using
      (hp.trans (Nat.le_add_right _ _) : 1≤cellCount n m (support x.p).card (support x.q).card)
  exact_mod_cast fp

end
end GameUniqueness.EquilibriumCertificates.CommonAnswer
