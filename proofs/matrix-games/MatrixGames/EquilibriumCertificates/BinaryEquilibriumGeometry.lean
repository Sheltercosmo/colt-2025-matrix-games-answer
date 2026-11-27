import MatrixGames.EquilibriumCertificates.CommonAnswerRadius
import MatrixGames.EquilibriumCertificates.InteriorEquilibriumPacking

/-! # Coordinates for a two-by-two matrix and its nearest mixed cycle

The interaction and the two indifference numerators reconstruct the original
matrix from its bottom-right entry. The distance to the two closed cycle
cones is also the largest coordinate projection error divided by two. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Real Finset Set CommonAnswer
open scoped BigOperators
noncomputable section
abbrev Board := Fin 2→Fin 2→ℝ

def interaction (A : Board) := A 0 0-A 0 1-A 1 0+A 1 1
def pNum (A : Board) := A 1 1-A 1 0
def qNum (A : Board) := A 1 1-A 0 1
def restore (v h p q : ℝ) : Board := ![![v+h-p-q,v-q],![v-p,v]]
def mix (p : ℝ) : Fin 2→ℝ := ![p,1-p]
def edge (p : ℝ) := min p (1-p)
def clip (p : ℝ) := max 0 (min 1 p)
def anchor (h v : ℝ) := if h=0 then 1/2 else clip (v/h)

theorem restore_board (A : Board) : restore (A 1 1) (interaction A) (pNum A) (qNum A)=A := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [restore,interaction,pNum,qNum]
  ring

theorem numbers (v h p q : ℝ) : interaction (restore v h p q)=h ∧ pNum (restore v h p q)=p ∧ qNum (restore v h p q)=q := by
  simp [interaction,pNum,qNum,restore]; ring

theorem mix_strategy {p : ℝ} (lo : 0≤p) (hi : p≤1) : IsStrategy (mix p) := by
  refine ⟨?_,?_⟩
  · intro i; fin_cases i <;> simp [mix] <;> linarith
  · simp [mix,Fin.sum_univ_two]

theorem strategy_coordinates {p : Fin 2→ℝ} (hp : IsStrategy p) : p=mix (p 0) ∧ p 0∈Icc (0:ℝ) 1 := by
  have h := hp.2
  rw [Fin.sum_univ_two] at h
  refine ⟨?_,hp.1 _,?_⟩
  · funext i; fin_cases i <;> simp [mix]
    linarith
  · linarith [hp.1 1]

theorem gain_coordinates (A : Board) (p q : ℝ) :
    let v := baseline A (mix p) (mix q)
    let y := interaction A*q-qNum A
    let z := interaction A*p-pNum A
    rowPay A (mix q) 0-v=(1-p)*y ∧ rowPay A (mix q) 1-v= -p*y ∧
    v-colPay A (mix p) 0= -(1-q)*z ∧ v-colPay A (mix p) 1=q*z := by
  simp only [rowPay,colPay,baseline,Fin.sum_univ_two,mix,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,interaction,pNum,qNum]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem valid_iff {A : Board} {p q ε : ℝ} (p0 : 0≤p) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) :
    Good A ε (mix p) (mix q) ↔
      (1-p)*(interaction A*q-qNum A)≤ε ∧ -p*(interaction A*q-qNum A)≤ε ∧
      -(1-q)*(interaction A*p-pNum A)≤ε ∧ q*(interaction A*p-pNum A)≤ε := by
  obtain ⟨r0,r1,c0,c1⟩ := gain_coordinates A p q
  rw [←r0,←r1,←c0,←c1]
  constructor
  · intro g; exact ⟨g.2.2.1 0,g.2.2.1 1,g.2.2.2 0,g.2.2.2 1⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨mix_strategy p0 p1,mix_strategy q0 q1,?_,?_⟩
    · intro i; fin_cases i; exact a; exact b
    · intro j; fin_cases j; exact c; exact d

def mixed (A : Board) := (0<pNum A ∧ pNum A < interaction A ∧ 0<qNum A ∧ qNum A < interaction A) ∨
  (interaction A<pNum A ∧ pNum A<0 ∧ interaction A<qNum A ∧ qNum A<0)

def pureSaddle (A : Board) := ∃ p : ℝ,p∈({0,1}:Set ℝ) ∧ ∃ q : ℝ,q∈({0,1}:Set ℝ) ∧ Good A 0 (mix p) (mix q)

theorem no_pure_iff (A : Board) : ¬pureSaddle A ↔ mixed A := by

  have z0 : (0:ℝ) ≤ 0 := le_rfl
  have z1 : (0:ℝ) ≤ 1 := zero_le_one
  have o1 : (1:ℝ) ≤ 1 := le_rfl
  have zz := valid_iff (A:=A) (ε:=0) z0 z1 z0 z1
  have zo := valid_iff (A:=A) (ε:=0) z0 z1 z1 o1
  have oz := valid_iff (A:=A) (ε:=0) z1 o1 z0 z1
  have oo := valid_iff (A:=A) (ε:=0) z1 o1 z1 o1
  simp only [sub_zero, mul_zero, zero_sub, one_mul, neg_zero, zero_mul, neg_mul,
    neg_nonpos, le_refl, true_and, and_true, mul_one, sub_self, sub_nonpos,
    neg_sub, neg_neg] at zz zo oz oo
  have e : pureSaddle A ↔ Good A 0 (mix 0) (mix 0) ∨ Good A 0 (mix 0) (mix 1) ∨
      Good A 0 (mix 1) (mix 0) ∨ Good A 0 (mix 1) (mix 1) := by
    unfold pureSaddle
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨p,(rfl|rfl),q,(rfl|rfl),g⟩ <;> tauto
    · rintro (g|g|g|g)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, g⟩
      · exact ⟨0, Or.inl rfl, 1, Or.inr rfl, g⟩
      · exact ⟨1, Or.inr rfl, 0, Or.inl rfl, g⟩
      · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, g⟩
  rw [e,zz,zo,oz,oo]
  unfold mixed
  constructor
  · intro h
    simp only [not_or,not_and_or,not_le] at h
    rcases h with ⟨(a|a),(b|b),(c|c),(d|d)⟩ <;>
      first | (left; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
            | (right; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
  · intro h; rintro (g|g|g|g) <;> rcases h with h|h <;> rcases h with ⟨h1,h2,h3,h4⟩ <;> rcases g with ⟨g1,g2⟩ <;> linarith

def cycleDistance (A : Board) := (min
  (max 0 (max (A 0 1) (A 1 0)-min (A 0 0) (A 1 1)))
  (max 0 (max (A 0 0) (A 1 1)-min (A 0 1) (A 1 0))))/2

def intervalViolation (h x : ℝ) := max 0 (max (min 0 h-x) (x-max 0 h))

theorem distance_coordinates (A : Board) :
    2*cycleDistance A = max (intervalViolation (interaction A) (pNum A))
      (intervalViolation (interaction A) (qNum A)) := by
  have ord : (max (A 0 0) (A 1 1)-min (A 0 1) (A 1 0))-
      (max (A 0 1) (A 1 0)-min (A 0 0) (A 1 1))=interaction A := by
    unfold interaction
    linarith [max_add_min (A 0 0) (A 1 1), max_add_min (A 0 1) (A 1 0)]
  have expand (a b c d : ℝ) : max a b-min c d =
      max (max (a-c) (a-d)) (max (b-c) (b-d)) := by
    rcases le_total a b with u|u <;> rcases le_total c d with v|v <;>
      simp only [min_def,max_def] <;> split_ifs <;> linarith
  unfold cycleDistance intervalViolation
  rw [show ∀ a : ℝ, 2*(a/2)=a by intro; ring]
  by_cases sh : 0 ≤ interaction A
  · rw [min_eq_left (max_le_max_left _ (by linarith)), min_eq_left sh, max_eq_right sh,expand]
    have e1 : A 0 1-A 0 0 = pNum A-interaction A := by unfold pNum interaction; ring
    have e2 : A 1 0-A 0 0 = qNum A-interaction A := by unfold qNum interaction; ring
    have e3 : A 0 1-A 1 1 = -(qNum A) := by unfold qNum; ring
    have e4 : A 1 0-A 1 1 = -(pNum A) := by unfold pNum; ring
    rw [e1,e2,e3,e4]; simp only [zero_sub]
    apply le_antisymm
    all_goals apply (fun {a b : ℝ} (u : ∀ z, b ≤ z → a ≤ z) => u b le_rfl)
    all_goals intro z; simp only [max_le_iff]; tauto
  · have sh' := le_of_not_ge sh
    rw [min_eq_right (max_le_max_left _ (by linarith)), min_eq_right sh', max_eq_left sh',expand]
    have e1 : A 0 0-A 0 1 = interaction A-pNum A := by unfold pNum interaction; ring
    have e2 : A 0 0-A 1 0 = interaction A-qNum A := by unfold qNum interaction; ring
    have e3 : A 1 1-A 0 1 = qNum A := rfl
    have e4 : A 1 1-A 1 0 = pNum A := rfl
    rw [e1,e2,e3,e4]; simp only [sub_zero]
    apply le_antisymm
    all_goals apply (fun {a b : ℝ} (u : ∀ z, b ≤ z → a ≤ z) => u b le_rfl)
    all_goals intro z; simp only [max_le_iff]; tauto

theorem anchor_in (h v : ℝ) : anchor h v ∈ Icc (0:ℝ) 1 := by
  unfold anchor clip; split
  · constructor <;> norm_num
  · exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem residual_pos {h : ℝ} (hp : 0<h) (v : ℝ) :
    |h*anchor h v-v| = intervalViolation h v := by
  simp only [anchor,if_neg hp.ne',intervalViolation,min_eq_left hp.le,max_eq_right hp.le,zero_sub,clip]
  rcases le_total v 0 with a|a
  · have b := div_nonpos_of_nonpos_of_nonneg a hp.le
    rw [min_eq_right (by linarith),max_eq_left b,mul_zero,zero_sub,abs_neg,abs_of_nonpos a,
      max_eq_left (show v-h ≤ -v by linarith),max_eq_right (show 0 ≤ -v by linarith)]
  · rcases le_total v h with b|b
    · rw [min_eq_right ((div_le_one hp).2 b),max_eq_right (div_nonneg a hp.le),
        mul_div_cancel₀ v hp.ne',sub_self,abs_zero,max_eq_left (max_le (by linarith) (by linarith))]
    · rw [min_eq_left ((one_le_div hp).2 b),max_eq_right zero_le_one,mul_one,
        abs_of_nonpos (by linarith),max_eq_right (show -v ≤ v-h by linarith),max_eq_right (show 0 ≤ v-h by linarith)]
      ring

theorem anchor_residual (h v : ℝ) : |h*anchor h v-v| = intervalViolation h v := by
  rcases lt_trichotomy h 0 with hn|rfl|hp
  · have hpos : 0 < -h := neg_pos.mpr hn
    have r := residual_pos hpos (-v)
    have aa : anchor (-h) (-v) = anchor h v := by simp [anchor,hn.ne,hpos.ne']
    have bb : intervalViolation (-h) (-v) = intervalViolation h v := by
      simp only [intervalViolation,min_eq_left hpos.le,max_eq_right hpos.le,
        min_eq_right hn.le,max_eq_left hn.le,zero_sub,neg_neg,sub_zero]
      rw [show -v - -h = h-v by ring,max_comm v]
    rw [aa,bb] at r
    rw [←r,show -h*anchor h v- -v = -(h*anchor h v-v) by ring,abs_neg]
  · simp only [zero_mul,zero_sub,abs_neg,intervalViolation,min_self,max_self,sub_zero]
    rcases le_total v 0 with hv|hv
    · rw [abs_of_nonpos hv,max_eq_left (show v ≤ -v by linarith),max_eq_right (show 0 ≤ -v by linarith)]
    · rw [abs_of_nonneg hv,max_eq_right (show -v ≤ v by linarith),max_eq_right hv]
  · exact residual_pos hp v

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
