import MatrixGames.EquilibriumCertificates.KnockoutBudget
import MatrixGames.EquilibriumCertificates.MixedActionMeasurements

/-! # Scheduling histories, matches, and fresh measurements -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ}

/-- Compile disjoint fixed-time blocks of history-dependent experiments into
one ordinary rule. The fallback supplies every time outside these blocks. -/
def scheduleBatches {I : Type*} (base : Rule n m) (start K : I → ℕ) (b : (i : I) → LinearBatch n m (K i)) :
    Rule n m := by
  classical
  let active (t : ℕ) (u : Σ i,Fin (K i)) := t=start u.1+u.2.val
  let c (t : ℕ) (h : Past) := if ok : ∃ u,active t u then
    (b ok.choose.1).cell (pastPrefix (start ok.choose.1) h) ok.choose.2 else base.cell t h
  have cm (t : ℕ) : Measurable (c t) := by
    by_cases ok : ∃ u, active t u
    · simp only [c,dif_pos ok]; exact ((b _).cell_m.eval).comp (measurable_pastPrefix _)
    · simpa only [c,dif_neg ok] using base.cell_m t
  exact {base with cell := c,cell_m := cm}

theorem scheduleBatches_runs {I : Type*} (base : Rule n m) (start K : I → ℕ)
    (b : (i : I) → LinearBatch n m (K i)) (inj : Injective (fun u : Σ i,Fin (K i) => start u.1+u.2.val))
    (i : I) (k : Fin (K i)) (h : Past) :
    (scheduleBatches base start K b).cell (start i+k.val) h = (b i).cell (pastPrefix (start i) h) k := by
  classical
  have hit : ∃ u : Σ i,Fin (K i),start i+k.val=start u.1+u.2.val := ⟨⟨i,k⟩,rfl⟩
  simp only [scheduleBatches,dif_pos hit]
  have eq : hit.choose=⟨i,k⟩ := inj hit.choose_spec.symm
  exact congrArg (fun u : Σ i,Fin (K i) => (b u.1).cell (pastPrefix (start u.1) h) u.2) eq

theorem scheduleBatches_before {I : Type*} (base : Rule n m) (start K : I → ℕ)
    (b : (i : I) → LinearBatch n m (K i)) {H : ℕ} (after : ∀ i,H≤start i) (ω : Tape n m) :
    ∀ t≤H,atStage (scheduleBatches base start K b) ω t=atStage base ω t := by
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro le; have pre := ih (by omega)
    have hist := congrArg Prod.snd pre
    change history (scheduleBatches base start K b) ω t=history base ω t at hist
    have miss : ¬∃ u : Σ i,Fin (K i), t=start u.1+u.2.val := by rintro ⟨u,eq⟩; have := after u.1; omega
    unfold atStage; congr 1
    have cell : (scheduleBatches base start K b).cell t = base.cell t := by funext h; simp [scheduleBatches,miss]
    simp only [history,cell,hist]

namespace Knockout

def roundStart (O H : ℕ) (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => O
  | h+1 => roundStart O H K h+contestants H h*K h

theorem roundStart_mono (O H : ℕ) (K : ℕ → ℕ) : Monotone (roundStart O H K) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

abbrev Match (H : ℕ) := Σ g : Fin (H+1), Fin (contestants H g)
def startOf (O H : ℕ) (K : ℕ → ℕ) (z : Match H) := roundStart O H K z.1 + z.2.val*K z.1

theorem origin_le_start (O H : ℕ) (K : ℕ → ℕ) (z : Match H) : O≤startOf O H K z :=
  ((roundStart_mono O H K) (show 0≤z.1.val from Nat.zero_le _)).trans (Nat.le_add_right _ _)

theorem batch_ends_before_round (O H : ℕ) (K : ℕ → ℕ) (z : Match H) :
    startOf O H K z+K z.1 ≤ roundStart O H K (z.1.val+1) := by
  unfold startOf
  rw [roundStart,Nat.add_assoc,←Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ z.2.isLt) _

theorem match_time_injective (O H : ℕ) (K : ℕ → ℕ) (pos : ∀ g,0<K g) :
    Injective (fun u : Σ z : Match H,Fin (K z.1) => startOf O H K u.1+u.2.val) := by
  rintro ⟨⟨g,i⟩,a⟩ ⟨⟨h,j⟩,b⟩ eq
  have ord (z z' : Match H) (hz : z.1<z'.1) :
      startOf O H K z + K z.1 ≤ startOf O H K z' :=
    (batch_ends_before_round O H K z).trans (((roundStart_mono O H K) (show z.1.val+1≤z'.1.val from hz)).trans
      (Nat.le_add_right _ _))
  have eg : g=h := by
    apply le_antisymm <;> apply le_of_not_gt
    · intro lt; have hh := ord ⟨h,j⟩ ⟨g,i⟩ lt
      change startOf O H K ⟨h,j⟩+K h≤startOf O H K ⟨g,i⟩ at hh
      change startOf O H K ⟨g,i⟩+a.val=startOf O H K ⟨h,j⟩+b.val at eq
      have lim : b.val<K h := b.isLt; omega
    · intro lt; have hh := ord ⟨g,i⟩ ⟨h,j⟩ lt
      change startOf O H K ⟨g,i⟩+K g≤startOf O H K ⟨h,j⟩ at hh
      change startOf O H K ⟨g,i⟩+a.val=startOf O H K ⟨h,j⟩+b.val at eq
      have lim : a.val<K g := a.isLt; omega
  subst h
  change roundStart O H K g+i.val*K g+a.val = roundStart O H K g+j.val*K g+b.val at eq
  have id : i.val*K g+a.val=j.val*K g+b.val := by omega
  have div (i : ℕ) (a : Fin (K g)) : (i*K g+a.val)/K g=i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (pos _),Nat.div_eq_of_lt a.isLt,Nat.zero_add]
  have ij : i=j := Fin.ext (by simpa only [div] using congrArg (fun x => x / K g) id)
  subst j
  have ab : a=b := Fin.ext (Nat.add_left_cancel id)
  subst b; rfl

theorem stage_prefix_nested {s t : ℕ} (h : s≤t) (x : Past) :
    pastPrefix s (pastPrefix t x)=pastPrefix s x := by
  refine Prod.ext rfl ?_; funext j
  by_cases js : j<s
  · simp [pastPrefix,js,js.trans_le h]
  · simp [pastPrefix,js]

theorem measurable_winner {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    (leaf : ℕ → I) (Y : Ω → ℕ → ℕ → ℝ) (mY : ∀ g j,Measurable (fun x => Y x g j)) (g j : ℕ) :
    Measurable (fun x => winner leaf (Y x) g j) := by
  induction g generalizing j with
  | zero => exact measurable_const
  | succ g ih =>
    have eq : (fun x => winner leaf (Y x) (g+1) j) = fun x => if Y x g (2*j)<Y x g (2*j+1)
        then winner leaf (Y x) g (2*j+1) else winner leaf (Y x) g (2*j) := by
      funext x; by_cases h : Y x g (2*j) < Y x g (2*j+1) <;> simp only [winner,h,ite_true,ite_false]
    rw [eq]; exact (ih _).ite (measurableSet_lt (mY _ _) (mY _ _)) (ih _)

theorem winner_before {I : Type*} (leaf : ℕ → I) (Y Z : ℕ → ℕ → ℝ) (g k : ℕ)
    (eq : ∀ r<g,∀ j,Y r j=Z r j) : winner leaf Y g k=winner leaf Z g k := by
  induction g generalizing k with
  | zero => rfl
  | succ g ih =>
    simp only [winner,eq g (Nat.lt_succ_self g)]
    exact ih _ (fun r lt => eq r (Nat.lt_succ_of_lt lt))

end Knockout
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
