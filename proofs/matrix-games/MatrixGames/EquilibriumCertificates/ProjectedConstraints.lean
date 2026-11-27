import MatrixGames.EquilibriumCertificates.SupportEnvelope
import Mathlib.Analysis.Convex.Radon

/-! # Small row witnesses for a coordinate projection of a payoff slice -/
namespace GameUniqueness.EquilibriumCertificates.ThinGames
open Set Module
open scoped BigOperators
noncomputable section
variable {n m : ℕ}

def rowForm (A : Fin n → Fin m → ℝ) (i : Fin n) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun q := rowPay A q i
  map_add' q r := by simp [rowPay,mul_add,Finset.sum_add_distrib]
  map_smul' t q := by
    simp only [rowPay,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

def feasible (F : Set (Fin m → ℝ)) (A : Fin n → Fin m → ℝ) (v : ℝ) :=
  {q | q∈F ∧ ∀ i,rowPay A q i≤v}

theorem convex_feasible {F : Set (Fin m → ℝ)} (cv : Convex ℝ F) (A : Fin n → Fin m → ℝ) (v : ℝ) :
    Convex ℝ (feasible F A v) := by
  have eq : feasible F A v=F∩⋂ i : Fin n,{q | rowPay A q i≤v} := by ext; simp [feasible]
  rw [eq]; exact cv.inter (convex_iInter fun i => convex_halfSpace_le (rowForm A i).isLinear v)

theorem compact_feasible {F : Set (Fin m → ℝ)} (cf : IsCompact F) (A : Fin n → Fin m → ℝ) (v : ℝ) :
    IsCompact (feasible F A v) := by
  have eq : feasible F A v=F∩⋂ i : Fin n,{q | rowPay A q i≤v} := by ext; simp [feasible]
  rw [eq]; apply cf.inter_right <| isClosed_iInter fun i => isClosed_le ?_ continuous_const
  unfold rowPay; fun_prop

/-- If all row constraints exclude a convex region of the slice, at most
m+1 rows already exclude it. -/
theorem exclusion_witness [NeZero n] {F D : Set (Fin m → ℝ)} (cv : Convex ℝ F) (dv : Convex ℝ D)
    (A : Fin n → Fin m → ℝ) (v : ℝ) (excl : ∀ q∈feasible F A v,q∉D) :
    ∃ s : Finset (Fin n), s.card≤m+1 ∧ ∀ q∈F,(∀ i∈s,rowPay A q i≤v) → q∉D := by
  classical
  let G (i : Fin n) := (F∩D)∩{q | rowPay A q i≤v}
  have ge (i) : Convex ℝ (G i) := (cv.inter dv).inter (convex_halfSpace_le (rowForm A i).isLinear v)
  by_contra! no
  have all : (⋂ i ∈ (Finset.univ : Finset (Fin n)),G i).Nonempty := by
    apply Convex.helly_theorem' (𝕜:=ℝ) (fun i _ => ge i)
    intro s _ small
    have bound : s.card≤m+1 := by simpa using small
    obtain ⟨q,hq,hr,hd⟩ := no s bound
    exact ⟨q,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ⟨⟨hq,hd⟩,hr i hi⟩⟩
  obtain ⟨q,hq⟩ := all
  have each i : q∈G i := mem_iInter₂.mp hq i (Finset.mem_univ _)
  exact excl q ⟨(each 0).1.1,fun i => (each i).2⟩ (each 0).1.2

/-- The complete coordinate projection of a feasible payoff region is
certified by at most 2(m+1) of the original labeled row constraints.
Each point allowed by these witnesses has a feasible completion with the
same specified coordinate. -/
theorem projection_witnesses [NeZero n] {F : Set (Fin m → ℝ)} (cv : Convex ℝ F) (cf : IsCompact F)
    (A : Fin n → Fin m → ℝ) (v : ℝ) (ne : (feasible F A v).Nonempty) (j : Fin m) :
    ∃ s : Finset (Fin n), s.card≤2*(m+1) ∧ ∀ q∈F,(∀ i∈s,rowPay A q i≤v) →
      ∃ y ∈ feasible F A v,y j=q j := by
  classical
  let K := feasible F A v
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hK : IsCompact K := compact_feasible cf A v
  obtain ⟨l,hl,lo⟩ := hK.exists_isMinOn ne (continuous_apply j).continuousOn
  obtain ⟨u,hu,hi⟩ := hK.exists_isMaxOn ne (continuous_apply j).continuousOn
  obtain ⟨L,cl,lb⟩ := exclusion_witness cv (convex_halfSpace_lt f.isLinear (l j)) A v (fun q hq => (show ¬q j<l j from not_lt.mpr (lo hq)))
  obtain ⟨U,cu,ub⟩ := exclusion_witness cv (convex_halfSpace_gt f.isLinear (u j)) A v (fun q hq => (show ¬u j<q j from not_lt.mpr (hi hq)))
  refine ⟨L∪U,(Finset.card_union_le ..).trans (by omega),?_⟩
  intro q hq ok
  have lower : l j≤q j := le_of_not_gt (lb q hq (fun i h => ok i (Finset.mem_union_left _ h)))
  have upper : q j≤u j := le_of_not_gt (ub q hq (fun i h => ok i (Finset.mem_union_right _ h)))
  have cv' : Convex ℝ (f '' K) := (convex_feasible cv A v).linear_image f
  exact cv'.ordConnected.out (mem_image_of_mem f hl) (mem_image_of_mem f hu) ⟨lower,upper⟩

end
end GameUniqueness.EquilibriumCertificates.ThinGames
