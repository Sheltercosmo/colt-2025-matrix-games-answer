import MatrixGames.EquilibriumCertificates.WeakSuccessDiscovery
import MatrixGames.EquilibriumCertificates.HiddenRowMatrices

/-! # Encoding a real label in the mass on the hidden row -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch.Labeled
open MeasureTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {r m k J : ℕ}

structure PairColumns (m k : ℕ) where
  code : Fin m → Option (Fin k × Bool)
  read : ∀ j : Fin k, ∀ b : Bool, ∃ v, code v=some (j,b)

def consecutive (m : ℕ) : PairColumns m (m/2) where
  code v := if h : v.val/2<m/2 then some (⟨v.val/2,h⟩,decide (v.val%2=1)) else none
  read j b := by
    cases b
    · let v : Fin m := ⟨2*j.val,by have := j.isLt; omega⟩
      refine ⟨v,?_⟩
      dsimp [v]; split_ifs with h
      · congr 2 <;> simp
      · have := j.isLt; omega
    · let v : Fin m := ⟨2*j.val+1,by have := j.isLt; omega⟩
      refine ⟨v,?_⟩
      dsimp [v]; split_ifs with h
      · congr 2 <;> simp [Nat.add_div]
      · have := j.isLt; omega

def cellTag (C : PairColumns m k) : Cell (r+1) (m+1) → Option (Fin r × Fin k) :=
  fun a => Fin.cases none (fun i => Fin.cases none (fun j => (C.code j).map (fun v => (i,v.1))) a.2) a.1

def baseRow (g : ℝ) : Option (Fin k × Bool) → ℝ
  | some (_,false) => -g
  | _ => g

def ordinaryPay (s : Option (Fin r)) (M : Marks r k) (i : Fin r) (g w B H t : ℝ) :
    Option (Fin k × Bool) → ℝ
  | none => B
  | some (j,side) => if M i=j then
      (if some i=s then (if side then (w-g)/t+g else (w+g)/t-g) else (if side then B else -H))
    else B

def board (C : PairColumns m k) (M : Marks r k) (s : Option (Fin r)) (g w B H t : ℝ) :
    Board (r+1) (m+1) :=
  Fin.cases (Fin.cases 0 (fun j => baseRow g (C.code j))) (fun i =>
    Fin.cases (-w) (fun j => ordinaryPay s M i g w B H t (C.code j)))

theorem locality (C : PairColumns m k) (M : Marks r k) (i : Fin r) (g w B H t : ℝ)
    (a : Cell (r+1) (m+1)) (outside : cellTag C a≠some (i,M i)) :
    board C M none g w B H 0 a.1 a.2 = board C M (some i) g w B H t a.1 a.2 := by
  rcases a with ⟨x,y⟩
  revert outside
  refine Fin.cases (by intros; rfl) (fun u => ?_) x
  refine Fin.cases (by intros; rfl) (fun v => ?_) y
  intro ha
  cases eq : C.code v with
  | none => simp [board,ordinaryPay,eq]
  | some entry =>
    rcases entry with ⟨j,b⟩
    simp only [cellTag,Fin.cases_succ,eq,Option.map_some,Option.some.injEq,Prod.mk.injEq,not_and] at ha
    by_cases d : u=i
    · subst u
      have ne : M i≠j := by intro h; exact ha (by simp [h])
      simp [board,ordinaryPay,eq,ne]
    · simp [board,ordinaryPay,eq,d]

theorem changeMark (C : PairColumns m k) (M : Marks r k) (s i : Fin r) (v : Fin k)
    (g w B H t : ℝ) (_ds : i≠s) (a : Cell (r+1) (m+1)) (old : cellTag C a≠some (i,M i))
    (fresh : cellTag C a≠some (i,v)) :
    board C M (some s) g w B H t a.1 a.2 = board C (update M i v) (some s) g w B H t a.1 a.2 := by
  rcases a with ⟨x,y⟩
  revert old fresh
  refine Fin.cases (by intros; rfl) (fun u => ?_) x
  refine Fin.cases (by intros; rfl) (fun j => ?_) y
  intro ha hb
  cases eq : C.code j with
  | none => simp [board,eq,ordinaryPay]
  | some entry =>
    rcases entry with ⟨v',b⟩
    simp only [cellTag,Fin.cases_succ,eq,Option.map_some,Option.some.injEq,Prod.mk.injEq,not_and] at ha hb
    by_cases d : u=i
    · subst u
      have ne₁ : M i≠v' := by intro h; exact ha (by simp [h])
      have ne₂ : v≠v' := by intro h; exact hb (by simp [h])
      simp [board,eq,ordinaryPay,ne₁,ne₂]
    · simp [board,ordinaryPay,eq,update_of_ne d]

theorem row_anchor (C : PairColumns m k) (M : Marks r k) (s : Fin r) (g w B H t : ℝ) (x : Fin (r+1)) :
    rowPay (board C M (some s) g w B H t) anchor x = board C M (some s) g w B H t x 0 := by
  simp [rowPay,anchor,mul_ite]

theorem mixture_column (C : PairColumns m k) (M : Marks r k) (s : Fin r) (t g w B H : ℝ) (j : Fin (m+1)) :
    colPay (board C M (some s) g w B H t) (mixture s t) j =
      (1-t)*board C M (some s) g w B H t 0 j + t * board C M (some s) g w B H t s.succ j := by
  unfold colPay; rw [Fin.sum_univ_succ]; simp [mixture,ite_mul]

theorem ordinary_security (C : PairColumns m k) (M : Marks r k) (s : Fin r) {t g w B H : ℝ}
    (ht : 0<t) (ht1 : t≤1) (wg : 0≤w) (gap : w≤g) (large : 2*g≤t*B) (j : Fin m) :
    w ≤ colPay (board C M (some s) g w B H t) (mixture s t) j.succ := by
  rw [mixture_column]
  have a : t*((w+g)/t)=w+g := by field_simp
  have b : t*((w-g)/t)=w-g := by field_simp
  have nonneg : 0≤g := wg.trans gap
  cases e : C.code j with
  | none => simp [board,baseRow,ordinaryPay,e]; nlinarith [mul_nonneg (sub_nonneg.mpr ht1) nonneg]
  | some info =>
    rcases info with ⟨v,f⟩
    cases f <;> simp [board,baseRow,ordinaryPay,e] <;> split_ifs <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) nonneg,mul_nonneg ht.le nonneg]

theorem baseline_eq (C : PairColumns m k) (M : Marks r k) (s : Fin r) (t g w B H : ℝ) :
    baseline (board C M (some s) g w B H t) (mixture s t) anchor = -t*w := by
  unfold baseline; simp_rw [row_anchor]; rw [Fin.sum_univ_succ]; simp [board,mixture,ite_mul]

theorem slacks (C : PairColumns m k) (M : Marks r k) (s : Fin r) {ε t g w B H : ℝ}
    (ht : 0<t) (ht1 : t≤1) (hw : 0<w) (gap : w≤g) (et : 2*t*w≤ε) (large : 2*g≤t*B) :
    (∀ a, w*(1-mixture s t a) ≤ rowSlack (board C M (some s) g w B H t) ε (mixture s t) anchor a) ∧
    (∀ j, w*(1-anchor j) ≤ colSlack (board C M (some s) g w B H t) ε (mixture s t) anchor j) := by
  have tw := mul_pos ht hw
  constructor
  · intro a; rw [rowSlack,baseline_eq,row_anchor]
    refine Fin.cases (by simp [board,mixture]; nlinarith) (fun v => ?_) a
    simp [board,mixture]; split_ifs <;> nlinarith
  · intro j; rw [colSlack,baseline_eq]
    refine Fin.cases (by rw [mixture_column]; simp [board,anchor]; nlinarith) (fun v => ?_) j
    simp only [anchor,Fin.succ_ne_zero,if_false,sub_zero,mul_one]
    nlinarith [ordinary_security (H:=H) C M s ht ht1 hw.le gap large v]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch.Labeled

