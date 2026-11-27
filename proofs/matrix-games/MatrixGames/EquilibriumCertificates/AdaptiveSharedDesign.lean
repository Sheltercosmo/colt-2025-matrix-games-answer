import MatrixGames.EquilibriumCertificates.UnilateralDesign
import MatrixGames.EquilibriumCertificates.AdaptiveContrastBlocks

/-! # One rounded shared design for a data-selected family of contrasts

A nominal budget of T draws plus one rounding draw per cell suffices for
all the normalized contrasts. The integer design is selected measurably
from finitely many count vectors. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.SharedDesign
open MeasureTheory ProbabilityTheory Real Set Finset BlockContrast
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def mass (u : J→I→ℝ) := ∑ j,(∑ i,|u j i|)^2

abbrev Counts (I : Type*) [Fintype I] (T : ℕ) := I→Fin (T+Fintype.card I+1)

def Fits (u : J→I→ℝ) {T : ℕ} (B : ℝ) (d : Counts I T) : Prop :=
  (∑ i,(d i).val) ≤ T+Fintype.card I ∧ (∀ i,0<(d i).val) ∧
  ∀ j, ∑ i,(u j i)^2 / (d i).val ≤ 2*B/T

theorem exists_counts [Nonempty I] (u : J→I→ℝ) {T : ℕ} (tp : 0<T) {B : ℝ} (bp : 0<B)
    (bound : mass u ≤ B) : ∃ d : Counts I T, Fits u B d := by
  classical
  have np : 0<(Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have tp' : 0<(T:ℝ) := Nat.cast_pos.mpr tp
  obtain ⟨w,wp,ws,wv⟩ := exists_positive_design u (div_pos bp np)
  let z := fun i => ⌈(T:ℝ)*w i⌉₊
  have zp i : 0<z i := Nat.ceil_pos.mpr (mul_pos tp' (wp i))
  have zle : ∑ i,z i ≤ T+Fintype.card I := by
    have e (i) : (z i:ℝ)≤(T:ℝ)*w i+1 := (Nat.ceil_lt_add_one (mul_nonneg tp'.le (wp i).le)).le
    have h := sum_le_sum (s:=univ) fun i _ => e i
    rw [sum_add_distrib,←mul_sum,ws,mul_one] at h
    exact_mod_cast (by simpa using h : (∑ i,(z i:ℝ))≤T+(Fintype.card I:ℝ))
  let d : Counts I T := fun i => ⟨z i,by have h := (single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans zle; omega⟩
  refine ⟨d,zle,zp,fun j => ?_⟩
  have wi := wv j
  change (∑ i,(u j i)^2/w i) ≤ mass u+Fintype.card I*(B/Fintype.card I) at wi
  rw [mul_div_cancel₀ B np.ne'] at wi
  calc
    _ ≤ ∑ i,(u j i)^2/((T:ℝ)*w i) := by
      apply sum_le_sum; intro i _
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos tp' (wp i)) (Nat.le_ceil _)
    _ = (∑ i,(u j i)^2/w i)/T := by
      rw [sum_div]; apply sum_congr rfl; intros; ring
    _ ≤ 2*B/T := div_le_div_of_nonneg_right (wi.trans (by linarith)) tp'.le

private theorem fits_m {T : ℕ} (B : ℝ) (d : Counts I T) :
    MeasurableSet {u : J→I→ℝ | Fits u B d} := by
  unfold Fits
  simp only [setOf_and,setOf_forall]
  have constant (p : Prop) : MeasurableSet {_u : J→I→ℝ | p} := by by_cases hp : p <;> simp [hp]
  apply MeasurableSet.inter (constant _)
  apply MeasurableSet.inter (MeasurableSet.iInter fun _ => constant _)
  exact .iInter fun j => measurableSet_le (by fun_prop) measurable_const

private def profileChoice {C : Type*} [Inhabited C] (f : C→Bool) : C := by
  classical exact if h : ∃ c, f c=true then h.choose else default

private theorem profileChoice_spec {C : Type*} [Inhabited C] {f : C→Bool} (h : ∃ c,f c=true) :
    f (profileChoice f)=true := by classical simpa only [profileChoice,dif_pos h] using h.choose_spec

def selected (T : ℕ) (B : ℝ) (u : J→I→ℝ) : Counts I T := by
  classical exact profileChoice (fun d => decide (Fits u B d))

theorem selected_m (T : ℕ) (B : ℝ) : Measurable (selected (I:=I) (J:=J) T B) := by
  classical
  apply (measurable_of_countable (f:=profileChoice (C:=Counts I T))).comp
  apply measurable_pi_lambda; intro d
  exact (measurable_of_countable (fun p : Prop => decide p)).comp (measurableSet_setOf.mp (fits_m B d))

theorem selected_fits [Nonempty I] {T : ℕ} (tp : 0<T) {B : ℝ} (bp : 0<B) {u : J→I→ℝ} (h : mass u≤B) :
    Fits u B (selected T B u) := by
  classical
  obtain ⟨d,hd⟩ := exists_counts u tp bp h
  apply of_decide_eq_true
  exact profileChoice_spec (f:=fun d : Counts I T => decide (Fits u B d)) ⟨d,decide_eq_true hd⟩

variable [Inhabited I] {T : ℕ}

abbrev Slot (d : Counts I T) := Σ i, Fin (d i).val

def route (d : Counts I T) (i : Fin (T+Fintype.card I)) : Option I :=
  if hi : i.val<Fintype.card (Slot d) then some (((Fintype.equivFin (Slot d)).symm ⟨i.val,hi⟩).1) else none

def readWeight (a : I→ℝ) (d : Counts I T) (i : Fin (T+Fintype.card I)) : ℝ :=
  match route d i with
  | none => 0
  | some k => a k / (d k).val

omit [Inhabited I] in
private theorem sum_padded {k N : ℕ} (le : k≤N) (f : Fin k→ℝ) :
    (∑ i : Fin N,if h : i.val<k then f ⟨i.val,h⟩ else 0)=∑ i,f i := by
  induction N with
  | zero =>
    have e : k=0 := by omega
    subst k; simp
  | succ N ih =>
    by_cases eq : k=N+1
    · subst k; simp
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc,Fin.val_last,dif_neg (by omega : ¬N<k),add_zero]
      exact ih (by omega)

omit [Inhabited I] in
private theorem route_sum (d : Counts I T) (le : ∑ i,(d i).val ≤ T+Fintype.card I) (f : Option I→ℝ)
    (zero : f none=0) :
    (∑ i,f (route d i))=∑ k,(d k).val*f (some k) := by
  have size : Fintype.card (Slot d) ≤ T+Fintype.card I := by
    simpa only [Slot,Fintype.card_sigma,Fintype.card_fin] using le
  let g := fun i : Fin (Fintype.card (Slot d)) => f (some (((Fintype.equivFin (Slot d)).symm i).1))
  have eq (i : Fin (T+Fintype.card I)) : f (route d i) =
      if hi : i.val<Fintype.card (Slot d) then g ⟨i.val,hi⟩ else 0 := by
    by_cases hi : i.val<Fintype.card (Slot d)
    · simp only [route,dif_pos hi,g]
    · simp only [route,dif_neg hi,zero]
  simp_rw [eq]
  rw [sum_padded size,←Equiv.sum_comp (Fintype.equivFin (Slot d))]
  simp [g,Fintype.sum_sigma,nsmul_eq_mul]

theorem route_target (d : Counts I T) (le : ∑ i,(d i).val ≤ T+Fintype.card I)
    (pos : ∀i,0<(d i).val) (a g : I→ℝ) :
    (∑ i,readWeight a d i * g ((route d i).getD default))=∑ i,a i*g i := by
  let f : Option I→ℝ := fun o => match o with | none => 0 | some k => a k / (d k).val * g k
  have eq i : readWeight a d i * g ((route d i).getD default)=f (route d i) := by
    unfold readWeight; cases route d i <;> simp [f]
  simp_rw [eq]
  rw [route_sum d le f rfl]
  apply sum_congr rfl; intro i _
  have nz : ((d i).val:ℝ)≠0 := Nat.cast_ne_zero.mpr (pos i).ne'
  dsimp [f]; field_simp

omit [Inhabited I] in
theorem route_energy (d : Counts I T) (le : ∑ i,(d i).val ≤ T+Fintype.card I)
    (pos : ∀i,0<(d i).val) (a : I→ℝ) :
    (∑ i,(readWeight a d i)^2)=∑ i,(a i)^2/(d i).val := by
  let f : Option I→ℝ := fun o => match o with | none => 0 | some k => (a k / (d k).val)^2
  have eq i : (readWeight a d i)^2=f (route d i) := by unfold readWeight; cases route d i <;> simp [f]
  simp_rw [eq]
  rw [route_sum d le f rfl]
  apply sum_congr rfl; intro i _
  have nz : ((d i).val:ℝ)≠0 := Nat.cast_ne_zero.mpr (pos i).ne'
  dsimp [f]; field_simp; ring

variable {n m : ℕ} [NeZero n] [NeZero m]
abbrev Len (n m T : ℕ) := T+Fintype.card (Cell n m)

def cells (T : ℕ) (B : ℝ) (u : Past→J→Cell n m→ℝ) (h : Past) (i : Fin (Len n m T)) :=
  (route (selected T B (u h)) i).getD default

attribute [irreducible] readWeight selected

def batch (T : ℕ) (B : ℝ) (u : Past→J→Cell n m→ℝ) (mu : Measurable u) (j : J) :
    LinearBatch n m (Len n m T) where
  cell := cells T B u
  weight h i := readWeight (u h j) (selected T B (u h)) i
  cell_m := (measurable_of_countable (f:=fun d : Counts (Cell n m) T => fun i : Fin (Len n m T) => (route d i).getD default)).comp ((selected_m T B).comp mu)
  weight_m := by
    apply measurable_pi_lambda; intro i
    let f := fun z : (Cell n m→ℝ)×Counts (Cell n m) T => readWeight z.1 z.2 i
    have mf : Measurable f := by
      apply measurable_from_prod_countable; intro d
      change Measurable (fun x : Cell n m→ℝ => readWeight x d i)
      unfold readWeight
      cases route d i with
      | none => exact measurable_const
      | some k => exact (measurable_pi_apply k).div_const _
    change Measurable (f ∘ fun h : Past => (u h j,selected T B (u h)))
    have mm : Measurable (fun h : Past => (u h j,selected T B (u h))) := (mu.eval (a:=j)).prodMk ((selected_m T B).comp mu)
    exact mf.comp mm

theorem batch_score {T : ℕ} (tp : 0<T) {B : ℝ} (bp : 0<B) (u : Past→J→Cell n m→ℝ) (mu : Measurable u)
    (h : Past) (small : mass (u h)≤B) (j : J) (A : Fin n→Fin m→ℝ) :
    (batch T B u mu j).score A h = ∑ i,u h j i*A i.1 i.2 :=
  route_target _ (selected_fits tp bp small).1 (selected_fits tp bp small).2.1 (u h j) (fun i => A i.1 i.2)

theorem batch_proxy {T : ℕ} (tp : 0<T) {B : ℝ} (bp : 0<B) (u : Past→J→Cell n m→ℝ) (mu : Measurable u)
    (h : Past) (small : mass (u h)≤B) (j : J) (c : ℝ≥0) :
    (∑ i, sqNN ((batch T B u mu j).weight h i)*c:ℝ≥0) ≤ ⟨2*B/T*c,by positivity⟩ := by
  change ((∑ i, sqNN ((batch T B u mu j).weight h i)*c:ℝ≥0):ℝ) ≤ _
  push_cast
  change (∑ i, (readWeight (u h j) (selected T B (u h)) i)^2*c) ≤ _
  rw [←sum_mul,route_energy _ (selected_fits tp bp small).1 (selected_fits tp bp small).2.1]
  exact mul_le_mul_of_nonneg_right ((selected_fits tp bp small).2.2 j) c.2

/-- A single integer query design estimates every contrast picked by the
pilot. The event restricting the pilot can be chosen after specifying the
true matrix. -/
theorem family_tail {T : ℕ} (tp : 0<T) {B : ℝ} (bp : 0<B) (u : Past→J→Cell n m→ℝ) (mu : Measurable u)
    (small : ∀ h,mass (u h)≤B) (P : Rule n m) (H : ℕ)
    (runs : ∀ i : Fin (Len n m T),∀ h, P.cell (H+i.val) h = cells T B u (pastPrefix H h) i)
    {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (cp : 0<c) (E : CellLaws A c) {d : ℝ} (dp : 0<d)
    (S : Set Past) (ms : MeasurableSet S) :
    law E {ω | let h:=atStage P ω H; h∈S ∧ ∃ j,
      d < |(batch T B u mu j).readout H (atStage P ω (H+Len n m T)) -
        ∑ i,u h j i*A i.1 i.2|} ≤
      law E ((fun ω => atStage P ω H) ⁻¹' S) * Fintype.card J *
        ENNReal.ofReal (2*exp (-d^2*T/(4*B*c))) := by
  classical
  let v : ℝ≥0 := ⟨2*B/T*c,by positivity⟩
  have vp : 0<v := by change 0<2*B/T*(c:ℝ); positivity
  have single (j : J) := operational_batch_tail P (batch T B u mu j) E H runs vp
    (fun h => batch_proxy tp bp u mu h (small h) j c) dp S ms
  have eq : -d^2/(2*(v:ℝ)) = -d^2*T/(4*B*c) := by dsimp [v]; field_simp; ring
  simp only [batch_score tp bp u mu _ (small _) _ _,eq] at single
  let e := fun j : J => {ω : Tape n m | atStage P ω H∈S ∧
    d < |(batch T B u mu j).readout H (atStage P ω (H+Len n m T))-
      ∑ i,u (atStage P ω H) j i*A i.1 i.2|}
  have sub : {ω | let h:=atStage P ω H; h∈S ∧ ∃ j, d < |(batch T B u mu j).readout H
    (atStage P ω (H+Len n m T))-∑ i,u h j i*A i.1 i.2|} ⊆ ⋃ j,e j := by
    rintro ω ⟨sh,j,hj⟩; exact mem_iUnion.mpr ⟨j,sh,hj⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  exact (sum_le_sum (fun i _ => single i)).trans_eq (by simp [nsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.SharedDesign
