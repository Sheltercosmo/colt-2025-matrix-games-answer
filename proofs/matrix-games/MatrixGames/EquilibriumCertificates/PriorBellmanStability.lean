import MatrixGames.EquilibriumCertificates.PointwisePriorRecursion
import MatrixGames.EquilibriumCertificates.BehavioralTableCoordinates
import MatrixGames.EquilibriumCertificates.DualEquilibriumErrorTraces

/-! Stability of the full finite-prior Bellman recursion under historywise report errors. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open FiniteExperiment ReportLottery OrderedRing Finset
open scoped BigOperators
noncomputable section
variable {I J Q Y T O : Type*} [Fintype I] [Fintype J] [Fintype Q] [Fintype Y] [Fintype T] [Nonempty O]

open Classical in
def missed (good : I→O→Prop) (e : I→ℝ) (x : O) := ∑ i, if good i x then 0 else e i

private theorem best_report (good : I→O→Prop) (e : I→ℝ) :
    let v := (∑ i,e i)-greatestReward good e
    (∃ x : O, missed good e x=v) ∧ ∀ x, v≤missed good e x := by
  classical
  rw [←least_report]
  have cost (x : O) : FiniteExperiment.miss (signature good x) e=missed good e x := by
    simp [FiniteExperiment.miss,signature,missed]
  obtain ⟨s,_,hs⟩ := exists_mem_eq_inf' univ_nonempty (fun s : Profile good => FiniteExperiment.miss s.val e)
  obtain ⟨x,hx⟩ := s.2
  constructor
  · exact ⟨x,(cost x).symm.trans (by rw [hx]; exact hs.symm)⟩
  · intro x
    exact (inf'_le (fun s : Profile good => FiniteExperiment.miss s.val e) (mem_univ ⟨_,x,rfl⟩)).trans_eq (cost x)

private theorem min_close {u v x y c : ℝ} (hu : |u-v|≤c) (hx : |x-y|≤c) : |min u x-min v y|≤c := by
  obtain ⟨f,b⟩ := abs_le.mp hu
  obtain ⟨r,s⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · have h : min v y≤min (u+c) (x+c) := min_le_min (by linarith) (by linarith)
    rw [min_add_add_right] at h; linarith
  · have h : min u x≤min (v+c) (y+c) := min_le_min (by linarith) (by linarith)
    rw [min_add_add_right] at h; linarith

private theorem stop_close (g : I→O→Prop) (g' : J→O→Prop) (c : T→ℝ) (z : I→ℝ) (z' : J→ℝ)
    (U a : ℝ) (ap : 0≤a) (cmp : ∀ x, |missed g z x-missed g' z' x|≤a) :
    |stopPrice g U c z-stopPrice g' U c z'|≤a := by
  obtain ⟨⟨x,hx⟩,h⟩ := best_report g z
  obtain ⟨⟨y,hy⟩,h'⟩ := best_report g' z'
  apply min_close (by simpa using ap)
  have l := (abs_le.mp (cmp x)).1
  have r := (abs_le.mp (cmp y)).2
  rw [hx] at l; rw [hy] at r
  exact abs_le.mpr ⟨by linarith [h' x],by linarith [h y]⟩

def likelihood (obs : I→Q→Lottery (Option Y)) : (h : ℕ)→Address Q Y h→I→ℝ
  | 0,_,_ => 1
  | _+1,none,_ => 1
  | k+1,some ((q,y),g),i => (obs i q).mass (some y)*likelihood obs k g i

theorem likelihood_bounds (obs : I→Q→Lottery (Option Y)) (h : ℕ) (g : Address Q Y h) (i : I) :
    0≤likelihood obs h g i ∧ likelihood obs h g i≤1 := by
  induction h with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ h ih =>
    cases g with
    | none => exact ⟨zero_le_one,le_rfl⟩
    | some v =>
      obtain ⟨⟨q,y⟩,v⟩ := v
      have one := (single_le_sum (fun j _ => (obs i q).nonneg j) (mem_univ (some y))).trans_eq (obs i q).total
      exact ⟨mul_nonneg ((obs i q).nonneg _) (ih v).1,mul_le_one₀ one (ih v).1 (ih v).2⟩

def root : (h : ℕ)→Address Q Y h
  | 0 => PUnit.unit
  | _+1 => none

theorem root_likelihood (obs : I→Q→Lottery (Option Y)) (h : ℕ) (i : I) : likelihood obs h (root h) i=1 := by
  cases h <;> rfl

theorem history_count (h : ℕ) :
    Fintype.card (Address Q Y h)=(∑ t∈Finset.range (h+1),(Fintype.card Q*Fintype.card Y)^t) := by
  induction h with
  | zero => simp [Address]
  | succ h ih =>
    change Fintype.card (Option ((Q×Y)×Address Q Y h))=_
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_prod,ih]
    conv_rhs => rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ',←Finset.mul_sum]

private theorem least_close [Nonempty Q] (f g : Q→ℝ) {c : ℝ} (bound : ∀ q,|f q-g q|≤c) :
    |least f-least g|≤c := by
  obtain ⟨x,_,hx⟩ := exists_mem_eq_inf' univ_nonempty f
  obtain ⟨y,_,hy⟩ := exists_mem_eq_inf' univ_nonempty g
  have h := (abs_le.mp (bound x)).1
  have h' := (abs_le.mp (bound y)).2
  exact abs_le.mpr ⟨by dsimp [least]; linarith [inf'_le g (mem_univ x)],by dsimp [least]; linarith [inf'_le f (mem_univ y)]⟩

/-- The two environment spaces can be different. The experiment and weights on
target environments agree, and each comparison ranges over every real report. -/
theorem bellman_close [Nonempty Q] (o : T→Q→Lottery (Option Y)) (p : I→Q→Lottery (Option Y))
    (p' : J→Q→Lottery (Option Y)) (g : I→O→Prop) (g' : J→O→Prop) (U a : ℝ) (ap : 0≤a)
    (h : ℕ) (c : T→ℝ) (z : I→ℝ) (z' : J→ℝ)
    (good : ∀ (v : Address Q Y h) (x : O),
      |missed g (fun i => z i*likelihood p h v i) x - missed g' (fun j => z' j*likelihood p' h v j) x|≤a) :
    |boundedPriorValue (Sum.elim o p) g U h c z - boundedPriorValue (Sum.elim o p') g' U h c z'|≤
      Fintype.card (Address Q Y h)*a := by
  induction h generalizing c z z' with
  | zero =>
    have term := stop_close g g' c z z' U a ap (fun x => by simpa only [root_likelihood,mul_one] using good (root 0) x)
    simpa [boundedPriorValue_zero,Address] using term
  | succ h ih =>
    have term := stop_close g g' c z z' U a ap (fun x => by simpa only [root_likelihood,mul_one] using good (root (h+1)) x)
    have kid (q : Q) (y : Y) := ih (fun t => c t*(o t q).mass (some y))
      (fun i => z i*(p i q).mass (some y)) (fun j => z' j*(p' j q).mass (some y)) (by
        intro w x
        simpa only [likelihood,mul_assoc] using good (some ((q,y),w)) x)
    have Jpos : 0<Fintype.card (Address Q Y h) := by
      letI : Nonempty (Address Q Y h) := ⟨root h⟩
      exact Fintype.card_pos
    have qp : 1≤Fintype.card Q := Fintype.card_pos
    have u : a≤(Fintype.card (Address Q Y (h+1)):ℝ)*a := by
      apply le_mul_of_one_le_left ap
      change (1:ℝ)≤(Fintype.card (Option ((Q×Y)×Address Q Y h)):ℝ)
      simp [Fintype.card_option]; positivity
    have many : (Fintype.card Y:ℝ)*((Fintype.card (Address Q Y h):ℝ)*a)≤(Fintype.card (Address Q Y (h+1)):ℝ)*a := by
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ap
      change _≤(Fintype.card (Option ((Q×Y)×Address Q Y h)):ℝ)
      rw [Fintype.card_option,Fintype.card_prod,Fintype.card_prod]
      push_cast
      have bound := Nat.mul_le_mul_right (Fintype.card (Address Q Y h)) (Nat.mul_le_mul_right (Fintype.card Y) qp)
      exact_mod_cast (show Fintype.card Y*Fintype.card (Address Q Y h)≤ _ by simpa using bound.trans (Nat.le_succ _))
    rw [boundedPriorValue_succ,boundedPriorValue_succ]
    apply min_close (term.trans u)
    rw [add_sub_add_left_eq_sub]
    apply least_close
    intro q
    simp only [Sum.elim_inl,Sum.elim_inr,add_sub_add_left_eq_sub]
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun y _ => kid q y).trans ?_)
    simpa using many

end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
