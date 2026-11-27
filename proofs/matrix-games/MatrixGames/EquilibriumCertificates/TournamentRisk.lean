import MatrixGames.EquilibriumCertificates.OperationalKnockout

/-! # Conditional selection of the decisive matches and final score -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
open MeasureTheory ProbabilityTheory Real Set Function Augmentation
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m a k : ℕ} [NeZero a] [NeZero k]
variable (T : Setup n m a k)

omit [NeZero a] [NeZero k] in
private theorem ancestors_valid {H h anchor : ℕ} (hh : h<H) (ar : anchor<2^H) (b : Fin 2) :
    2*parent anchor (h+1)+b.val < contestants H h := by
  have eq : 2^(H-(h+1))*2^(h+1)=(2:ℕ)^H := by rw [←pow_add]; congr 1; omega
  have next : parent anchor (h+1)<2^(H-(h+1)) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (eq ▸ ar)
  have split : contestants H h=2*(2^(H-(h+1))) := by
    unfold contestants; rw [show H-h=H-(h+1)+1 by omega,pow_succ,Nat.mul_comm]
  rw [split]; have := b.isLt; omega

private theorem max_anchor (N : ℕ) [NeZero N] (v : Past → Fin N → ℝ)
    (mv : ∀ j,Measurable (fun h => v h j)) :
    ∃ i : Past → Fin N,Measurable i ∧ ∀ h j,v h j≤ v h (i h) := by
  classical
  letI : MeasurableSpace (Finset (Fin N)) := ⊤
  letI : DiscreteMeasurableSpace (Finset (Fin N)) := ⟨fun _ => trivial⟩
  let S (h : Past) := Finset.univ.filter fun j => ∀ l,v h l≤v h j
  have ns h : (S h).Nonempty := by
    obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ (v h) Finset.univ_nonempty
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l => best l (Finset.mem_univ _)⟩⟩
  let choose (s : Finset (Fin N)) := if hs : s.Nonempty then hs.choose else 0
  have mS : Measurable S := by
    apply measurable_to_countable'; intro s
    have eq : S ⁻¹' {s} = ⋂ j : Fin N,if j∈s then {h | ∀ l,v h l≤v h j} else {h | ∀ l,v h l≤v h j}ᶜ := by
      ext h
      simp only [mem_preimage,mem_singleton_iff,mem_iInter]
      constructor
      · intro e j; have ij : j∈S h↔j∈s := e ▸ Iff.rfl
        simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at ij
        by_cases is : j∈s
        · rw [if_pos is]; exact ij.mpr is
        · rw [if_neg is]; exact fun win => is (ij.mp win)
      · intro h'; ext j
        simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
        by_cases is : j∈s
        · simpa only [if_pos is,mem_setOf_eq,is,iff_true] using h' j
        · simpa only [if_neg is,mem_compl_iff,mem_setOf_eq,is,iff_false] using h' j
    rw [eq]; apply MeasurableSet.iInter; intro j
    have ms : MeasurableSet {h | ∀ l,v h l≤v h j} := by
      rw [setOf_forall]; exact MeasurableSet.iInter fun l => measurableSet_le (mv _) (mv _)
    split <;> first | exact ms | exact ms.compl
  refine ⟨fun h => choose (S h),(measurable_of_countable choose).comp mS,fun h j => ?_⟩
  have hbest : choose (S h)∈S h := by simp only [choose,dif_pos (ns h)]; exact (ns h).choose_spec
  exact (Finset.mem_filter.mp hbest).2 j

def rootMatch : Match T.depth := ⟨⟨T.depth,Nat.lt_succ_self _⟩,⟨0,by unfold contestants; positivity⟩⟩
def finalScore (h : Past) := scoreAt T (rootMatch T) h

private theorem selectable {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c)
    (Q : Rule n m) (g : Fin (T.depth+1))
    (runs : ∀ z : Match T.depth,∀ i : Fin (width T z.1),∀ h,
      Q.cell (clock T z+i.val) h=(matchBatch T z).cell (pastPrefix (clock T z) h) i)
    (hs : 0<T.samples g) {d : ℝ} (dp : 0<d)
    (ix : Past → Fin (contestants T.depth g)) (mix : Measurable ix) :
    (law E).real {ω | let root:=atStage Q ω T.origin; let endp:=atStage Q ω (stop T); let z : Match T.depth := ⟨g,ix root⟩
      d < |scoreAt T z endp-payoff T A root (survivor T z endp)|} ≤ 2*exp (-d^2*T.samples g/(2*c)) := by
  let M := Fin (contestants T.depth g)
  let F (j : M) := {ω | let root:=atStage Q ω T.origin; let endp:=atStage Q ω (stop T)
                         ix root=j ∧ d < |scoreAt T ⟨g,j⟩ endp-payoff T A root (survivor T ⟨g,j⟩ endp)|}
  let X ω := ix (atStage Q ω T.origin)
  have mX : Measurable X := mix.comp (measurable_atStage Q _)
  let r := 2*exp (-d^2*T.samples g/(2*c))
  have each (j : M) : (law E).real (F j) ≤ (law E).real (X ⁻¹' {j})*r :=
    match_error T hc E Q ⟨g,j⟩ (runs _) hs dp (ix ⁻¹' {j}) (mix (measurableSet_singleton _))
  have sub : {ω | let root:=atStage Q ω T.origin; let endp:=atStage Q ω (stop T); let z : Match T.depth := ⟨g,ix root⟩
                      d < |scoreAt T z endp-payoff T A root (survivor T z endp)|} ⊆ ⋃ j,F j := by
    intro ω h; exact mem_iUnion.mpr ⟨X ω,rfl,h⟩
  apply (measureReal_mono (μ:=law E) sub).trans ((measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum (fun j _ => each j)).trans ?_))
  rw [←Finset.sum_mul,sum_measureReal_preimage_singleton _ (fun j _ => mX (measurableSet_singleton j))]
  simp [r]

/-- The returned scalar upper-envelope estimate is within ε/16 of the
maximum true payoff over all leaves with probability at least 1-exp(-L).
The portfolio may be selected arbitrarily by the initial history. -/
theorem maximum_estimation {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c)
    (Q : Rule n m) (runs : ∀ z : Match T.depth,∀ i : Fin (width T z.1),∀ h,
      Q.cell (clock T z+i.val) h=(matchBatch T z).cell (pastPrefix (clock T z) h) i)
    {ε L : ℝ} (he : 0<ε) (hL : 1≤L) (tuned : ∀ g,T.samples g=allocationSize ε c L g)
    (surj : ∀ i : Fin k,∃ j : Fin (2^T.depth), T.leaf j.val=i) :
    (law E).real {ω | let root:=atStage Q ω T.origin; let endp:=atStage Q ω (stop T)
                      (∃ i, finalScore T endp + ε/16 < payoff T A root i) ∨
                      (∀ i, payoff T A root i + ε/16 < finalScore T endp)} ≤ exp (-L) := by
  classical
  let H := T.depth
  haveI : NeZero (2^T.depth) := ⟨pow_ne_zero _ (by decide)⟩
  have mv (i : Fin (2^T.depth)) : Measurable (fun r => payoff T A r (T.leaf i)) := by
    unfold payoff; exact measurable_const.mul (Finset.measurable_sum _ fun j _ => T.portfolio_m.eval.mul_const _)
  obtain ⟨anchor,ma,best⟩ := max_anchor (2^T.depth) _ mv
  let root ω := atStage Q ω T.origin
  let endp ω := atStage Q ω (stop T)
  let Y ω := allScores T (endp ω)
  let pay ω := payoff T A (root ω)
  let chosen ω := (anchor (root ω)).val
  let w ω := T.leaf (chosen ω)
  let M ω := pay ω (w ω)
  let winnerpay ω := pay ω (survivor T (rootMatch T) (endp ω))
  let ρ g := 2*exp (-(radius ε g)^2*T.samples g/(2*c))
  have rp g : 0<radius ε g := by dsimp [radius]; positivity
  have tp g : 0<T.samples g := by rw [tuned]; exact allocation_positive he (by exact_mod_cast hc) (by linarith) _
  have branch (g : Fin H) (b : Fin 2) : (law E).real {ω | let j:=2*parent (chosen ω) (g.val+1)+b.val
      radius ε g < |Y ω g j-pay ω (winner T.leaf (Y ω) g j)|} ≤ ρ g := by
    let g' : Fin (T.depth+1) := ⟨g.val,by have := g.isLt; dsimp [H] at this; omega⟩
    let f (i : Fin (2^T.depth)) : Fin (contestants T.depth g') := ⟨2*parent i.val (g.val+1)+b.val,ancestors_valid g.isLt i.isLt b⟩
    let ix h := f (anchor h)
    have hh := selectable T hc E Q g' runs (tp g') (rp g') ix ((measurable_of_countable f).comp ma)
    convert hh using 1
    apply congrArg (law E).real
    ext ω
    have eq := score_index T (⟨g',ix (root ω)⟩ : Match T.depth) (endp ω)
    change (_ < |allScores T (endp ω) g.val _ - _|) ↔ (_ < |scoreAt T ⟨g',ix (root ω)⟩ (endp ω) - _|)
    rw [←eq]; rfl
  have loss := loss_probability (law E) T.leaf Y pay chosen H (radius ε) ρ branch
  have anchor0 ω : parent (chosen ω) H=0 := Nat.div_eq_of_lt (anchor (root ω)).isLt
  simp_rw [anchor0] at loss
  change (law E).real {ω | winnerpay ω + ∑ h∈Finset.range H,2*radius ε h < M ω} ≤ _ at loss
  let f := rootMatch T
  let z := fun _ : Past => f.2
  have enderr := selectable T hc E Q f.1 runs (tp f.1) (rp f.1) z measurable_const
  change (law E).real {ω | radius ε H < |finalScore T (endp ω)-winnerpay ω|} ≤ ρ H at enderr
  let F := {ω | winnerpay ω + ∑ h∈Finset.range H,2*radius ε h < M ω}
  let G := {ω | radius ε H < |finalScore T (endp ω)-winnerpay ω|}
  have sub : {ω | (∃ i, finalScore T (endp ω)+ε/16 < pay ω i) ∨ (∀ i,pay ω i+ε/16<finalScore T (endp ω))} ⊆ F ∪ G := by
    intro ω fail
    by_contra h
    have a : M ω ≤ winnerpay ω+∑ g∈Finset.range H,2*radius ε g := le_of_not_gt (fun b => h (Or.inl b))
    have b := abs_le.mp (le_of_not_gt (fun b => h (Or.inr b)) : |finalScore T (endp ω)-winnerpay ω| ≤ radius ε H)
    have rr : radius ε H≤ ε/512 := by
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=H) (by norm_num : (0:ℝ)≤7/8) (by norm_num)) (by positivity : 0≤ε/512)).trans_eq (mul_one _)
    have aa := cumulative_radius he.le H
    rcases fail with ⟨i,large⟩|all
    · obtain ⟨j,eq⟩ := surj i
      have mx : pay ω i≤M ω := eq ▸ best (root ω) j
      linarith
    · have mx : winnerpay ω +ε/16 < _ := all (survivor T f (endp ω))
      linarith
  have tot := (measureReal_mono (μ:=law E) sub).trans ((measureReal_union_le _ _).trans (add_le_add loss enderr))
  have rs : ∑ h : Fin H,2*ρ h ≤ exp (-L)/2 := by simpa only [ρ,tuned] using tournament_error he (by exact_mod_cast hc) hL H
  have rr : ρ H ≤ exp (-L)/2 := by
    have v := round_error he (by exact_mod_cast hc : 0<(c:ℝ)) hL H
    have a := pow_le_one₀ (n:=H) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
    dsimp [ρ]; rw [tuned]
    exact v.trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans (by linarith only [exp_pos (-L)]))
  exact tot.trans (by linarith only [rs,rr])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
