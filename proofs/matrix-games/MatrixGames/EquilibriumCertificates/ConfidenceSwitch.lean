import MatrixGames.EquilibriumCertificates.RandomBoardCertificates
import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem
import MatrixGames.AtomicNonuniquenessWitnesses

/-! # A fixed matrix whose cheapest certificate changes with confidence

One distinguished row pays one against every column. The remaining rows
are divided into equally sized groups. Each group has one catastrophic
column. Concentrating the column strategy saves footprint; spreading it
makes all of these row deviations statistically inexpensive. -/

namespace GameUniqueness.EquilibriumCertificates.ConfidenceSwitch
open Real
open scoped BigOperators ENNReal NNReal
noncomputable section
abbrev Labels (k : ℕ) := Option (Fin k × Fin k)
abbrev rows (k : ℕ) := Fintype.card (Labels k)
def index (k : ℕ) := Fintype.equivFin (Labels k)
def distinguished (k : ℕ) := index k none
def matrix (k : ℕ) (i : Fin (rows k)) (j : Fin k) : ℝ :=
  match (index k).symm i with
  | none => 1
  | some (g,_) => if j=g then -(k:ℝ)^2 else 0

theorem row_count (k : ℕ) : rows k = k^2+1 := by simp [rows,Labels,pow_two]

private theorem top_entry (k : ℕ) (j : Fin k) : matrix k (distinguished k) j = 1 := by
  simp [matrix,distinguished]

private theorem top_row (k : ℕ) {q : Fin k → ℝ} (hq : IsStrategy q) :
    rowPay (matrix k) q (distinguished k) = 1 := by simp [rowPay,top_entry,hq.2]

private theorem ordinary (k : ℕ) (q : Fin k → ℝ) (g u : Fin k) :
    rowPay (matrix k) q (index k (some (g,u))) = -(k:ℝ)^2*q g := by
  simp [rowPay,matrix,ite_mul]

private theorem pcol (k : ℕ) (j : Fin k) : colPay (matrix k) (pureAction (distinguished k)) j = 1 := by
  classical
  simp [colPay,pureAction,ite_mul,top_entry]

private theorem pbase (k : ℕ) {q : Fin k → ℝ} (hq : IsStrategy q) :
    baseline (matrix k) (pureAction (distinguished k)) q = 1 := by
  classical
  simp [baseline,pureAction,ite_mul,top_row k hq]

private theorem entry_le (k : ℕ) (i : Fin (rows k)) (j : Fin k) : matrix k i j ≤ 1 := by
  unfold matrix
  cases (index k).symm i with
  | none => simp
  | some v => obtain ⟨g,u⟩ := v; dsimp only; split <;> nlinarith [sq_nonneg (k:ℝ)]

private theorem row_le (k : ℕ) {q : Fin k → ℝ} (hq : IsStrategy q) (i : Fin (rows k)) :
    rowPay (matrix k) q i ≤ 1 := by
  rw [←hq.2]
  exact Finset.sum_le_sum (fun j _ => by simpa using mul_le_mul_of_nonneg_right (entry_le k i j) (hq.1 j))

/-- Every mixed column strategy has an exact saddle with the distinguished row. -/
def witness (k : ℕ) (q : Fin k → ℝ) (hq : IsStrategy q) : StrictAnswer (matrix k) 1 where
  p := pureAction (distinguished k)
  q := q
  rowStrategy := isStrategy_pureAction _
  colStrategy := hq
  rowStrict i _ := by rw [rowSlack,pbase k hq]; linarith [row_le k hq i]
  colStrict j _ := by rw [colSlack,pbase k hq,pcol]; norm_num

private theorem pure_support {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    support (pureAction i) = {i} := by
  ext j
  by_cases e : j=i <;> simp [support,pureAction,e]

def uniform (k : ℕ) (_ : Fin k) : ℝ := 1/k
theorem uniform_strategy (k : ℕ) (hk : 0<k) : IsStrategy (uniform k) := by
  refine ⟨fun i => by dsimp [uniform]; positivity,?_⟩
  simp [uniform,nsmul_eq_mul,show (k:ℝ) ≠ 0 by positivity]

def rowCost {k : ℕ} (x : StrictAnswer (matrix k) 1) (i : Fin (rows k)) :=
  if x.p i<1 then (1-x.p i)^2/(rowSlack (matrix k) 1 x.p x.q i)^2 else 0
def colCost {k : ℕ} (x : StrictAnswer (matrix k) 1) (j : Fin k) :=
  if x.q j<1 then (1-x.q j)^2/(colSlack (matrix k) 1 x.p x.q j)^2 else 0
def cost {k : ℕ} (x : StrictAnswer (matrix k) 1) := (∑ i, rowCost x i) + ∑ j, colCost x j

theorem cost_precision {k : ℕ} (x : StrictAnswer (matrix k) 1) : precision 1 x = ENNReal.ofReal (cost x) := by
  simp [precision,cost,rowCost,colCost]

private theorem strategy_le {I : Type*} [Fintype I] {p : I → ℝ} (hp : IsStrategy p) (i : I) : p i≤1 := by
  rw [←hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

private theorem col_witness (k : ℕ) (q : Fin k → ℝ) (hq : IsStrategy q) (j : Fin k) :
    colCost (witness k q hq) j ≤ 1 := by
  change (if q j<1 then (1-q j)^2/(1-baseline (matrix k) _ q+colPay (matrix k) _ j)^2 else 0) ≤ _
  simp only [witness,pbase k hq,pcol]
  split
  · have h := hq.1 j
    have b := strategy_le hq j
    nlinarith [mul_nonneg h (sub_nonneg.mpr b)]
  · norm_num

private theorem top_cost (k : ℕ) (q : Fin k → ℝ) (hq : IsStrategy q) :
    rowCost (witness k q hq) (distinguished k) = 0 := by simp [rowCost,witness,pureAction]

private theorem ordinary_cost (k : ℕ) (q : Fin k → ℝ) (hq : IsStrategy q) (g u : Fin k) :
    rowCost (witness k q hq) (index k (some (g,u))) = 1/(2+(k:ℝ)^2*q g)^2 := by
  have ne : index k (some (g,u)) ≠ distinguished k := fun e => Option.noConfusion ((index k).injective e)
  change (if pureAction (distinguished k) (index k (some (g,u)))<1 then _ else 0) = _
  have z : pureAction (distinguished k) (index k (some (g,u))) = 0 := by simp [pureAction,ne]
  simp only [rowSlack,z,zero_lt_one,ite_true,sub_zero,one_pow,witness,pbase k hq,ordinary]
  ring

private theorem rows_witness (k : ℕ) (q : Fin k → ℝ) (hq : IsStrategy q) :
    (∑ i, rowCost (witness k q hq) i) = ∑ g : Fin k, ∑ _u : Fin k, 1/(2+(k:ℝ)^2*q g)^2 := by
  rw [←Equiv.sum_comp (index k),Fintype.sum_option]
  simp only [show index k none=distinguished k from rfl,top_cost,zero_add,Fintype.sum_prod_type,ordinary_cost]

theorem pure_witness (k : ℕ) (c : Fin k) :
    let x := witness k (pureAction c) (isStrategy_pureAction c)
    footprint x ≤ k^2+k ∧ cost x ≤ (k:ℝ)^2+k := by
  let q := pureAction c
  let x := witness k q (isStrategy_pureAction c)
  constructor
  · simp only [footprint,witness,pure_support,Finset.card_singleton,Fintype.card_fin]
    simp [cellCount,row_count,pow_two,add_comm]
  · unfold cost
    have C := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => col_witness k q (isStrategy_pureAction c) j)
    have single (g : Fin k) : 1/(2+(k:ℝ)^2*q g)^2 ≤ 1 := by
      have qpos := (isStrategy_pureAction c).1 g
      have npos : 0≤(k:ℝ)^2*q g := mul_nonneg (sq_nonneg _) qpos
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg ((k:ℝ)^2*q g)]
    have R := Finset.sum_le_sum (s:=Finset.univ) (fun g _ =>
      Finset.sum_le_sum (s:=Finset.univ (α:=Fin k)) (fun _ _ => single g))
    rw [rows_witness]
    simpa [nsmul_eq_mul,pow_two] using add_le_add R C

theorem uniform_witness (k : ℕ) (hk : 0<k) :
    let x := witness k (uniform k) (uniform_strategy k hk)
    footprint x ≤ (k^2+1)*k ∧ cost x ≤ (k:ℝ)+1 := by
  let q := uniform k
  let x := witness k q (uniform_strategy k hk)
  constructor
  · have c : (support q).card≤k := (Finset.card_le_univ _).trans_eq (by simp)
    change cellCount (Fintype.card (Fin (rows k))) (Fintype.card (Fin k))
      (support (pureAction (distinguished k))).card (support q).card ≤ _
    simp only [cellCount,pure_support,Finset.card_singleton,Fintype.card_fin,row_count,
      Nat.mul_one,Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_left (k^2) c]
  · have C := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => col_witness k q (uniform_strategy k hk) j)
    have z (g : Fin k) : (k:ℝ)^2*q g = k := by dsimp [q,uniform]; field_simp; ring
    have den : 0<(2+(k:ℝ))^2 := by positivity
    have B : (k:ℝ)*k*(1/(2+(k:ℝ))^2) ≤ 1 := by
      rw [mul_one_div,div_le_iff₀ den]
      nlinarith
    change (∑ i, rowCost (witness k q _) i) + _ ≤ _
    rw [rows_witness]
    simp only [z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    have := add_le_add B C
    simpa [add_comm] using this


private theorem pure_of_one {I : Type*} [Fintype I] {p : I → ℝ} (hp : IsStrategy p)
    (i : I) (hi : 1≤p i) : p=pureAction i := by
  classical
  have sum := hp.2
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at sum
  funext j
  by_cases e : j=i
  · subst j; simpa [pureAction] using le_antisymm (strategy_le hp i) hi
  · have b := Finset.single_le_sum (s:=Finset.univ.erase i) (fun a _ => hp.1 a)
      (Finset.mem_erase.mpr ⟨e,Finset.mem_univ j⟩)
    have h := hp.1 j
    simp [pureAction,e]
    linarith

private theorem baseline_bounds {k : ℕ} (x : StrictAnswer (matrix k) 1) :
    0<baseline (matrix k) x.p x.q ∧ baseline (matrix k) x.p x.q ≤ 1 := by
  constructor
  · by_cases hi : x.p (distinguished k)<1
    · have h := x.rowStrict _ hi
      rw [rowSlack,top_row k x.colStrategy] at h
      linarith
    · rw [pure_of_one x.rowStrategy _ (le_of_not_gt hi),pbase k x.colStrategy]
      norm_num
  · refine le_trans ?_ x.rowStrategy.2.le
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left (row_le k x.colStrategy i) (x.rowStrategy.1 i)

private theorem term_lower {w z : ℝ} (positive : w<1 → 0<z) (zle : z≤2) :
    1-2*w ≤ 4*(if w<1 then (1-w)^2/z^2 else 0) := by
  by_cases e : w<1
  · rw [if_pos e]
    have hz := positive e
    have zz : z^2≤4 := by nlinarith [mul_nonneg (sub_nonneg.mpr zle) (by linarith : 0≤2+z)]
    have b : (1-w)^2 ≤ 4*((1-w)^2/z^2) := by
      rw [←mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hz)]
      nlinarith [mul_le_mul_of_nonneg_left zz (sq_nonneg (1-w))]
    nlinarith [sq_nonneg w]
  · rw [if_neg e]; linarith [le_of_not_gt e]

private theorem sum_lower {I : Type*} [Fintype I] {p C : I → ℝ} (hp : IsStrategy p) (U : Finset I)
    (hn : ∀ i, 0≤C i) (terms : ∀ i ∈ U, 1-2*p i≤4*C i) :
    (U.card:ℝ)-2 ≤ 4*(∑ i, C i) := by
  have sub := Finset.sum_le_univ_sum_of_nonneg (s:=U) (fun i => hp.1 i)
  have non := Finset.sum_le_univ_sum_of_nonneg (s:=U) hn
  have bound := Finset.sum_le_sum terms
  rw [Finset.sum_sub_distrib,Finset.sum_const,←Finset.mul_sum,←Finset.mul_sum] at bound
  simp only [nsmul_eq_mul,mul_one] at bound
  rw [hp.2] at sub
  linarith

private theorem row_nn {k : ℕ} (x : StrictAnswer (matrix k) 1) (i : Fin (rows k)) : 0≤rowCost x i := by
  unfold rowCost; split <;> positivity
private theorem col_nn {k : ℕ} (x : StrictAnswer (matrix k) 1) (j : Fin k) : 0≤colCost x j := by
  unfold colCost; split <;> positivity

/-- All columns share an upper bound of two on their slacks. Summing the
inequality 1-2q_j ≤ (1-q_j)² avoids choosing an exceptional high-weight column. -/
theorem all_columns {k : ℕ} (x : StrictAnswer (matrix k) 1) :
    (k:ℝ)-2 ≤ 4*cost x := by
  have b := (baseline_bounds x).1
  have terms (j : Fin k) (_ : j∈Finset.univ) : 1-2*x.q j ≤ 4*colCost x j := by
    have cp : colPay (matrix k) x.p j ≤ 1 := by
      refine le_trans ?_ x.rowStrategy.2.le
      exact Finset.sum_le_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (entry_le k i j) (x.rowStrategy.1 i))
    exact term_lower (x.colStrict j) (by unfold colSlack; linarith)
  have B := sum_lower x.colStrategy Finset.univ (col_nn x) terms
  simp only [Finset.card_univ,Fintype.card_fin] at B
  unfold cost
  linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => row_nn x i)]

private def ordinaryIndex (k : ℕ) : (Fin k × Fin k) ↪ Fin (rows k) where
  toFun v := index k (some v)
  inj' := fun _ _ e => Option.some.inj ((index k).injective e)

/-- Every strict answer pays for many columns in its footprint or for the
unprotected row groups in its statistical precision. -/
theorem footprint_or_row_cost {k : ℕ} (x : StrictAnswer (matrix k) 1) :
    k^3 ≤ 2*footprint x ∨ (k:ℝ)^2-4 ≤ 8*cost x := by
  classical
  let q := (support x.q).card
  by_cases large : k ≤ 2*q
  · left
    have kk : q≤k := (Finset.card_le_univ _).trans_eq (by simp)
    have r := Finset.card_le_univ (support x.p)
    simp only [Fintype.card_fin] at r
    have b := cellCount_mono (n:=rows k) (m:=k) (Nat.zero_le (support x.p).card)
      (le_refl q) r kk
    change k^3 ≤ 2*cellCount (Fintype.card (Fin (rows k))) (Fintype.card (Fin k)) _ q
    simp only [Fintype.card_fin]
    have c : rows k*q≤cellCount (rows k) k (support x.p).card q := by simpa [cellCount] using b
    refine le_trans ?_ (Nat.mul_le_mul_left 2 c)
    rw [row_count]
    have := Nat.mul_le_mul_left (k^2) large
    nlinarith
  · right
    let U := (((support x.q)ᶜ ×ˢ (Finset.univ : Finset (Fin k))).map (ordinaryIndex k))
    have card : U.card=(k-q)*k := by simp [U,q,Finset.card_compl]
    have ku : k^2 ≤ 2*U.card := by
      rw [card]
      have kq : q≤k := (Finset.card_le_univ _).trans_eq (by simp)
      have e : k ≤ 2*(k-q) := by omega
      nlinarith [Nat.mul_le_mul_right k e]
    have hU (i) (hi : i ∈ U) : rowPay (matrix k) x.q i = 0 := by
      obtain ⟨⟨g,u⟩,ht,rfl⟩ := Finset.mem_map.mp hi
      have hg := Finset.mem_compl.mp (Finset.mem_product.mp ht).1
      have z : x.q g = 0 := by
        have : ¬0<x.q g := fun y => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩)
        linarith [x.colStrategy.1 g]
      simp only [ordinaryIndex,Function.Embedding.coeFn_mk,ordinary,z,mul_zero]
    have terms (i) (hi : i∈U) : 1-2*x.p i ≤ 4*rowCost x i :=
      term_lower (x.rowStrict i)
        (by rw [rowSlack,hU i hi]; linarith [(baseline_bounds x).2])
    have B := sum_lower x.rowStrategy U (row_nn x) terms
    have cr : (k:ℝ)^2 ≤ 2*(U.card:ℝ) := by exact_mod_cast ku
    unfold cost
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _ => col_nn x j)]

/-- The two competing costs as a function of log-confidence. -/
def profile (k : ℕ) (L : ℝ) := min ((k:ℝ)^2*L) ((k:ℝ)^3+k*L)

private def objective {k : ℕ} (L : ℝ) (x : StrictAnswer (matrix k) 1) := (footprint x:ℝ)+L*cost x

private theorem objective_eq {k : ℕ} {L : ℝ} (hl : 0≤L) (x : StrictAnswer (matrix k) 1) :
    ENNReal.ofReal (objective L x) = (footprint x:ℝ≥0∞) + ENNReal.ofReal L*precision 1 x := by
  have hc : 0≤cost x := add_nonneg (Finset.sum_nonneg (fun i _ => row_nn x i))
    (Finset.sum_nonneg (fun j _ => col_nn x j))
  rw [objective,ENNReal.ofReal_add (by positivity) (mul_nonneg hl hc),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul hl,cost_precision]

private theorem lower_objective {k : ℕ} (hk : 8≤k) {L : ℝ} (hL : 4≤L)
    (x : StrictAnswer (matrix k) 1) : profile k L / 16 ≤ objective L x := by
  have K : (8:ℝ)≤k := by exact_mod_cast hk
  have HH := all_columns x
  have f : 0≤(footprint x:ℝ) := by positivity
  have lpos : 0≤L := by linarith
  unfold objective
  rcases footprint_or_row_cost x with heavy|precise
  · have F : (k:ℝ)^3 ≤ 2*(footprint x:ℝ) := by exact_mod_cast heavy
    have H : (k:ℝ) ≤ 8*cost x := by linarith
    have B := min_le_right ((k:ℝ)^2*L) ((k:ℝ)^3+k*L)
    unfold profile
    nlinarith [mul_le_mul_of_nonneg_right H lpos, mul_nonneg lpos (by linarith : 0≤cost x)]
  · have H : (k:ℝ)^2 ≤ 16*cost x := by nlinarith [sq_nonneg ((k:ℝ)-4)]
    unfold profile
    nlinarith [min_le_left ((k:ℝ)^2*L) ((k:ℝ)^3+k*L),mul_le_mul_of_nonneg_right H lpos]

/-- Uniform constants over all grouped matrices and all log-confidences L≥4. -/
theorem envelope_bounds {k : ℕ} (hk : 8≤k) {L : ℝ} (hL : 4≤L) :
    ENNReal.ofReal (profile k L/16) ≤ certificateEnvelope (matrix k) 1 1 (ENNReal.ofReal L) ∧
    certificateEnvelope (matrix k) 1 1 (ENNReal.ofReal L) ≤ ENNReal.ofReal (4*profile k L) := by
  have hK : (8:ℝ)≤k := by exact_mod_cast hk
  have hL0 : 0≤L := by linarith
  have K := show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith [sq_nonneg ((k:ℝ)-1)]
  constructor
  · exact le_iInf (fun x => (ENNReal.ofReal_le_ofReal (lower_objective hk hL x)).trans_eq (objective_eq hL0 x))
  · have hp : 0<k := by omega
    let c : Fin k := ⟨0,hp⟩
    by_cases e : (k:ℝ)^2*L ≤ (k:ℝ)^3+k*L
    · let x := witness k (pureAction c) (isStrategy_pureAction c)
      have B := pure_witness k c
      have F : (footprint x:ℝ) ≤ (k:ℝ)^2+k := by exact_mod_cast B.1
      have H : cost x ≤ (k:ℝ)^2+k := B.2
      refine (iInf_le _ x).trans ((objective_eq hL0 x).symm.le.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [profile,min_eq_left e,objective]
      nlinarith [mul_le_mul_of_nonneg_left H hL0,mul_le_mul_of_nonneg_right K hL0,
        mul_le_mul_of_nonneg_right hL (sq_nonneg (k:ℝ))]
    · let x := witness k (uniform k) (uniform_strategy k hp)
      have B := uniform_witness k hp
      have F : (footprint x:ℝ) ≤ ((k:ℝ)^2+1)*k := by exact_mod_cast B.1
      have H : cost x ≤ (k:ℝ)+1 := B.2
      refine (iInf_le _ x).trans ((objective_eq hL0 x).symm.le.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [profile,min_eq_right (le_of_not_ge e),objective]
      have NN := mul_nonneg (show 0≤(k:ℝ) by positivity) (show 0≤(k:ℝ)^2-1 by linarith)
      have hk3 : (k:ℝ) ≤ (k:ℝ)^3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left H hL0,
        mul_le_mul_of_nonneg_right (show 1≤(k:ℝ) by linarith) hL0,
        mul_nonneg (show 0≤(k:ℝ) by positivity) hL0]

/-- The three scales 4, k, and k² alone exclude any affine law with
dimension-free comparison constants, even when its slope and intercept can
be chosen separately at each matrix. -/
theorem no_affine_comparison :
    ¬∃ (c C : ℝ) (s b : ℕ → ℝ), 0<c ∧ 0<C ∧ (∀ k, 0≤s k ∧ 0≤b k) ∧
      ∀ k, 8≤k → ∀ L : ℝ, 4≤L →
        c*profile k L ≤ s k*L+b k ∧ s k*L+b k ≤ C*profile k L := by
  rintro ⟨c,C,s,b,hc,hC,nn,bounds⟩
  let k := ⌈6*C/c⌉₊+8
  have hk : 8≤k := by dsimp [k]; omega
  have K : (8:ℝ)≤k := by exact_mod_cast hk
  have kp : 0<(k:ℝ) := by linarith
  have wide : 6*C/c < (k:ℝ) := by
    dsimp [k]; push_cast; linarith [Nat.le_ceil (6*C/c)]
  have cap := (bounds k hk 4 (by norm_num)).2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
  have lim := (bounds k hk ((k:ℝ)^2) (by nlinarith [sq_nonneg ((k:ℝ)-4)])).2.trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have low := (bounds k hk (k:ℝ) (by linarith)).1
  have exactk : profile k (k:ℝ) = (k:ℝ)^3 := by
    unfold profile
    rw [show (k:ℝ)^2*k=(k:ℝ)^3 by ring, min_eq_left (by nlinarith [sq_nonneg (k:ℝ)])]
  rw [exactk] at low
  have intercept : b k ≤ 4*C*(k:ℝ)^2 := by nlinarith [(nn k).1]
  have slope : s k ≤ 2*C*k := by
    have HH : s k*(k:ℝ)^2 ≤ (2*C*k)*(k:ℝ)^2 := by nlinarith [(nn k).2]
    exact le_of_mul_le_mul_right HH (sq_pos_of_pos kp)
  have clash := (div_lt_iff₀ hc).mp wide
  nlinarith [mul_le_mul_of_nonneg_right slope kp.le, mul_lt_mul_of_pos_right clash (sq_pos_of_pos kp)]

open AdaptiveExperiment

/-- Expected cost of the actual adaptive pointwise problem at log-confidence L. -/
def operationalCost (k : ℕ) (L : ℝ) := pointwise (matrix k) 1 1 (exp (-L))

private theorem confidence_small {L : ℝ} (hL : 4≤L) : exp (-L) ≤ 1/10 := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have pow := pow_le_pow_left₀ (by norm_num) h2 4
  rw [←Real.exp_nat_mul] at pow
  norm_num at pow
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((by linarith : (10:ℝ)≤exp 4).trans (exp_le_exp.mpr hL))

/-- Operational form of the switch at confidence 1-exp(-L), including
finiteness of the expected cost in the extended-real observation model. -/
theorem operational_bounds {k : ℕ} (hk : 8≤k) {L : ℝ} (hL : 4≤L) :
    operationalCost k L ≠ ⊤ ∧
    profile k L / (16*extractionConstant) ≤ (operationalCost k L).toReal ∧
    (operationalCost k L).toReal ≤ 110592 * profile k L := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  haveI : Nontrivial (Fin (rows k)) := Fin.nontrivial_iff_two_le.mpr (by rw [row_count]; nlinarith)
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero (rows k) := ⟨by rw [row_count]; omega⟩
  have H := pointwise_certificate_bounds (matrix k) (by norm_num : 0<(1:ℝ≥0)) (by norm_num : (0:ℝ)<1)
    (exp_pos (-L)) (confidence_small hL)
  have logid : log (1/exp (-L)) = L := by rw [log_div one_ne_zero (exp_ne_zero _),log_one,log_exp]; ring
  simp only [NNReal.coe_one,sqrt_one,logid] at H
  obtain ⟨lo,up⟩ := envelope_bounds hk hL
  have upper := H.2.trans (mul_le_mul_left' up 27648)
  change operationalCost k L ≤ _ at upper
  have ne : (27648:ℝ≥0∞)*ENNReal.ofReal (4*profile k L) ≠ ⊤ := by finiteness
  have fin := ne_top_of_le_ne_top ne upper
  refine ⟨fin,?_⟩
  have comp := lo.trans H.1
  change _ ≤ ENNReal.ofReal extractionConstant * operationalCost k L at comp
  have l := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) comp
  have u := ENNReal.toReal_mono ne upper
  have pos : 0≤profile k L := le_min (by positivity) (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal extractionConstant_pos.le] at l
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (mul_nonneg (by norm_num) pos)] at u
  constructor
  · rw [div_le_iff₀ (mul_pos (by norm_num) extractionConstant_pos)]
    linarith
  · linarith

/-- Uniform affine comparability already fails for the operational costs of
this single explicit family. The slope and intercept may be arbitrary
nonnegative functions of the fixed matrix. -/
theorem no_affine_operational_cost :
    ¬∃ (c C : ℝ) (s b : ℕ → ℝ), 0<c ∧ 0<C ∧ (∀ k, 0≤s k ∧ 0≤b k) ∧
      ∀ k, 8≤k → ∀ L : ℝ, 4≤L →
        c*(operationalCost k L).toReal ≤ s k*L+b k ∧ s k*L+b k ≤ C*(operationalCost k L).toReal := by
  rintro ⟨c,C,s,b,hc,hC,hn,aff⟩
  apply no_affine_comparison
  refine ⟨c/(16*extractionConstant),C*110592,s,b,div_pos hc (mul_pos (by norm_num) extractionConstant_pos),
    mul_pos hC (by norm_num),hn,?_⟩
  intro k hk L hL
  have H := (operational_bounds hk hL).2
  have A := aff k hk L hL
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left H.1 hc.le).trans A.1)
    exact le_of_eq (by ring)
  · exact A.2.trans ((mul_le_mul_of_nonneg_left H.2 hC.le).trans_eq (mul_assoc _ _ _).symm)
end
end GameUniqueness.EquilibriumCertificates.ConfidenceSwitch
