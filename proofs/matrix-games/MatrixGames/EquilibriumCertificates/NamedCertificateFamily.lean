import MatrixGames.EquilibriumCertificates.SerialCertificate
import MatrixGames.EquilibriumCertificates.NamedContrastGeometry
import MatrixGames.EquilibriumCertificates.SharedBaselineAssertions

/-! # Named tests for the two players

A side contributes one test for each nonpure coordinate and one common
baseline if it has any coordinate of mass at most one half. The index set can
be empty. Every violating board is separated by one member of the family. -/

namespace GameUniqueness.EquilibriumCertificates.NamedFamily
open AdaptiveExperiment BlockContrast RandomStartContrast SerialCertificate
open _root_.EquilibriumCertificates
open scoped BigOperators ENNReal NNReal
noncomputable section

variable {I : Type*} [Fintype I] {n m : ℕ}

def eligible (w : I → ℝ) : Option I → Prop
  | some i => w i < 1
  | none => ∃ i, w i ≤ 1/2

def sideSet (w : I → ℝ) : Finset (Option I) := by
  classical
  exact Finset.univ.filter (eligible w)

abbrev SideIx (w : I → ℝ) := ↥(sideSet w)

theorem mem_sideSet (w : I → ℝ) (j : Option I) : j ∈ sideSet w ↔ eligible w j := by
  classical
  simp [sideSet]

def member (w : I → ℝ) (j : Option I) (h : eligible w j) : SideIx w :=
  ⟨j,(mem_sideSet w j).mpr h⟩

def common (w s : I → ℝ) := by
  classical
  exact if h : ∃ i, w i≤1/2 then s (Classical.choose (exists_shared_slack w s h)) else 1

theorem common_attained (w s : I → ℝ) (h : ∃ i, w i≤1/2) :
    ∃ j, w j≤1/2 ∧ common w s=s j ∧ ∀ i, w i≤1/2 → s j≤s i := by
  let H := exists_shared_slack w s h
  exact ⟨Classical.choose H,(Classical.choose_spec H).1,by unfold common; rw [dif_pos h],
    (Classical.choose_spec H).2⟩

def coef (w : I → ℝ) (light heavy : I → Cell n m → ℝ) (base : Cell n m → ℝ) :
    Option I → Cell n m → ℝ
  | some i => if w i≤1/2 then light i else heavy i
  | none => base

def radius (w s : I → ℝ) : Option I → ℝ
  | some i => if w i≤1/2 then s i/4 else s i/2
  | none => common w s/4

structure Assertion (n m : ℕ) where
  coefficient : Cell n m → ℝ
  tolerance : ℝ
  nonzero : 0<totalWeight coefficient
  positive : 0<tolerance

def side (w s : I → ℝ) (light heavy : I → Cell n m → ℝ) (base : Cell n m → ℝ)
    (l : ∀ i, totalWeight (light i)=1) (b : totalWeight base=1)
    (h : ∀ i, totalWeight (heavy i)=2*(1-w i)) (pos : ∀ i, w i<1 → 0<s i)
    (j : SideIx w) : Assertion n m where
  coefficient := coef w light heavy base j.val
  tolerance := radius w s j.val
  nonzero := by
    obtain ⟨j,hj⟩ := j
    cases j with
    | none => simpa only [coef,b] using zero_lt_one (α:=ℝ)
    | some i =>
      have hi : w i<1 := (mem_sideSet w _).mp hj
      simp only [coef]
      split
      · rw [l]; norm_num
      · rw [h]; linarith
  positive := by
    obtain ⟨j,hj⟩ := j
    cases j with
    | none =>
      obtain ⟨i,hi,eq,_⟩ := common_attained w s ((mem_sideSet w _).mp hj)
      change 0<common w s/4
      rw [eq]
      have := pos i (by linarith)
      positivity
    | some i =>
      have hs := pos i ((mem_sideSet w _).mp hj)
      simp only [radius]
      split <;> positivity

variable {A : Fin n → Fin m → ℝ} {ε : ℝ}

def row (x : StrictAnswer A ε) := side x.p (rowSlack A ε x.p x.q)
  (rowRead x.q) (rowDeviation x.p x.q) (baseRead x.p x.q) (rowRead_l1 x.colStrategy)
  (baseRead_l1 x.rowStrategy x.colStrategy) (rowDeviation_l1 x.rowStrategy x.colStrategy) x.rowStrict

def col (x : StrictAnswer A ε) := side x.q (colSlack A ε x.p x.q)
  (colRead x.p) (colDeviation x.p x.q) (baseRead x.p x.q) (colRead_l1 x.rowStrategy)
  (baseRead_l1 x.rowStrategy x.colStrategy) (colDeviation_l1 x.rowStrategy x.colStrategy) x.colStrict

abbrev Ix (x : StrictAnswer A ε) := SideIx x.p ⊕ SideIx x.q

def assertions (x : StrictAnswer A ε) : Ix x → Assertion n m := Sum.elim (row x) (col x)

def gain (S : Assertion n m) (B : Fin n → Fin m → ℝ) :=
  deviationGain S.coefficient (Function.uncurry B)

theorem separates (x : StrictAnswer A ε) (hε : 0<ε) (B : Fin n → Fin m → ℝ)
    (bad : ¬Good B ε x.p x.q) :
    ∃ j : Ix x, (assertions x j).tolerance ≤ |gain (assertions x j) B-gain (assertions x j) A| := by
  by_contra! all
  apply bad
  apply good_of_named_assertions x hε B
  · intro i hi
    let j := member x.p (some i) (show x.p i<1 by linarith)
    have h := (all (.inl j)).le
    change |deviationGain (coef x.p (rowRead x.q) (rowDeviation x.p x.q) (baseRead x.p x.q) (some i)) _ - deviationGain (coef x.p (rowRead x.q) (rowDeviation x.p x.q) (baseRead x.p x.q) (some i)) _| ≤
      radius x.p (rowSlack A ε x.p x.q) (some i) at h
    simp only [coef,radius,if_pos hi,rowRead_gain] at h
    obtain ⟨k,hk,he,hm⟩ := common_attained x.p (rowSlack A ε x.p x.q) ⟨i,hi⟩
    let base := member x.p none ⟨i,hi⟩
    have hb := (all (.inl base)).le
    change |deviationGain (baseRead x.p x.q) (Function.uncurry B) - deviationGain (baseRead x.p x.q) (Function.uncurry A)| ≤ common x.p (rowSlack A ε x.p x.q)/4 at hb
    rw [he] at hb
    simp only [baseRead_gain] at hb
    exact ⟨h,hb.trans (div_le_div_of_nonneg_right (hm i hi) (by norm_num))⟩
  · intro i hi h1
    have h := (all (.inl (member x.p (some i) h1))).le
    change |deviationGain (coef x.p (rowRead x.q) (rowDeviation x.p x.q) (baseRead x.p x.q) (some i)) _ - deviationGain (coef x.p (rowRead x.q) (rowDeviation x.p x.q) (baseRead x.p x.q) (some i)) _| ≤
      radius x.p (rowSlack A ε x.p x.q) (some i) at h
    simpa only [coef,radius,if_neg (not_le.mpr hi),rowDeviation_gain] using h
  · intro j hj
    let i := member x.q (some j) (show x.q j<1 by linarith)
    have h := (all (.inr i)).le
    change |deviationGain (coef x.q (colRead x.p) (colDeviation x.p x.q) (baseRead x.p x.q) (some j)) _ - deviationGain (coef x.q (colRead x.p) (colDeviation x.p x.q) (baseRead x.p x.q) (some j)) _| ≤
      radius x.q (colSlack A ε x.p x.q) (some j) at h
    simp only [coef,radius,if_pos hj,colRead_gain] at h
    obtain ⟨k,hk,he,hm⟩ := common_attained x.q (colSlack A ε x.p x.q) ⟨j,hj⟩
    let base := member x.q none ⟨j,hj⟩
    have hb := (all (.inr base)).le
    change |deviationGain (baseRead x.p x.q) (Function.uncurry B) - deviationGain (baseRead x.p x.q) (Function.uncurry A)| ≤ common x.q (colSlack A ε x.p x.q)/4 at hb
    rw [he] at hb
    simp only [baseRead_gain] at hb
    exact ⟨h,hb.trans (div_le_div_of_nonneg_right (hm j hj) (by norm_num))⟩
  · intro j hj h1
    have h := (all (.inr (member x.q (some j) h1))).le
    change |deviationGain (coef x.q (colRead x.p) (colDeviation x.p x.q) (baseRead x.p x.q) (some j)) _ - deviationGain (coef x.q (colRead x.p) (colDeviation x.p x.q) (baseRead x.p x.q) (some j)) _| ≤
      radius x.q (colSlack A ε x.p x.q) (some j) at h
    simpa only [coef,radius,if_neg (not_le.mpr hj),colDeviation_gain] using h

/-- Rounding and inverse squared tolerance for one named assertion. -/
def rounding (S : Assertion n m) : ℝ := (contrastSupport S.coefficient).card

def difficulty (S : Assertion n m) : ℝ := (totalWeight S.coefficient)^2/S.tolerance^2

theorem pointwise_le_named_sum [NeZero n] [NeZero m] (x : StrictAnswer A ε) (hε : 0<ε)
    {c : ℝ≥0} (hc : 0<c) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    pointwise A c ε (δ+δ) ≤ 4*ENNReal.ofReal
      ((∑ i : Ix x, rounding (assertions x i)) +
        (18*(c:ℝ)*Real.log (8/δ))*(∑ i : Ix x, difficulty (assertions x i))) := by
  classical
  let S := assertions x
  let L := 18*(c:ℝ)*Real.log (8/δ)
  have hL : 0≤L := by
    have := Real.log_pos ((lt_div_iff₀ hδ).mpr (show 1*δ<8 by linarith))
    dsimp [L]; positivity
  choose T hn ht hgain hv hr he hlen using fun i : Ix x =>
    calibrated_assertion (S i).coefficient (S i).nonzero A hc (S i).positive hδ hδ'
  have sep (B : Fin n → Fin m → ℝ) (bad : ¬Good B ε x.p x.q) :
      ∃ i, (T i).tolerance ≤ |target (T i).design B-(T i).center| := by
    obtain ⟨i,hi⟩ := separates x hε B bad
    refine ⟨i,?_⟩
    rw [ht,hn,hgain,hgain]
    exact hi
  obtain ⟨k,hk⟩ := exists_nat_ge (8*(c:ℝ)*Real.log (2*n*m/δ)/ε^2)
  have budget : 8*(c:ℝ)*Real.log (2*n*m/δ) ≤ (k+1 : ℕ)*ε^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hε)).mp
    exact hk.trans (by simp)
  have upper := pointwise_le_finite_tests T (x.p,x.q) hε hδ.le hδ hc (Nat.zero_lt_succ k)
    budget hn hv hr he sep
  let C (i : Ix x) := rounding (S i)+L*difficulty (S i)
  have pos (i : Ix x) : 0≤C i := by
    unfold C rounding difficulty
    positivity
  have len (i : Ix x) : (T i).length ≤ ENNReal.ofReal (C i) := by
    have hh : ((T i).length:ℝ) ≤ C i := by
      apply (hlen i).trans_eq
      unfold C rounding difficulty contrastSupport L
      ring
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh
  have factor (i : Ix x) : 1+testError (T i) c ≤ (2:ℝ≥0∞) := by
    have one := (he i).trans (ENNReal.ofReal_le_ofReal hδ')
    rw [ENNReal.ofReal_one] at one
    calc _ ≤ 1+1 := add_le_add_left one _
         _ = _ := by norm_num
  have sub := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul' (len i) (factor i))
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i)] at sub
  have eq : (∑ i, C i) = (∑ i,rounding (S i))+L*∑ i,difficulty (S i) := by
    simp only [C,Finset.sum_add_distrib,Finset.mul_sum]
  calc
    _ ≤ 2*(∑ i, (T i).length*(1+testError (T i) c)) :=
      upper.trans (mul_le_mul_left' (min_le_left _ _) _)
    _ ≤ 2*(ENNReal.ofReal (∑ i,C i)*2) := mul_le_mul_left' sub _
    _ = _ := by rw [eq]; ring

end
end GameUniqueness.EquilibriumCertificates.NamedFamily
