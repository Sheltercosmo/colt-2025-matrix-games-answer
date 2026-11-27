import MatrixGames.FiniteMatrixMinimax
import Mathlib.Analysis.Convex.Combination

/-! # Variational inequalities from finite matrix minimax -/
namespace GameUniqueness.EquilibriumCertificates
open Set Filter
open scoped BigOperators Topology
noncomputable section

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem finite_diagonal [Fintype I] [Nonempty I] (M : I → I → ℝ)
    (mono : ∀ i j, 0 ≤ M i j + M j i) :
    ∃ p : I → ℝ, IsStrategy p ∧ ∀ j, 0≤∑ i, p i*M i j := by
  classical
  obtain ⟨v,p,q,hp,hq⟩ := exists_saddle M
  have pair i j : 0 ≤ q i*q j*(M i j + M j i) :=
    mul_nonneg (mul_nonneg (hq.1.1 _) (hq.1.1 _)) (mono i j)
  have swap : (∑ i, ∑ j, q i*q j*M j i) = ∑ i, ∑ j, q i*q j*M i j := by
    rw [Finset.sum_comm]; congr 1; funext i; apply Finset.sum_congr rfl; intro j _; ring
  have both := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    Finset.sum_nonneg (s:=Finset.univ) fun j _ => pair i j
  simp only [mul_add,Finset.sum_add_distrib,swap] at both
  have hv : ∑ i, ∑ j, q i*q j*M i j ≤ v := calc
    _ = ∑ i, q i*rowPay M q i := by
      simp only [rowPay,Finset.mul_sum]; congr 1; funext i; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ ∑ i, q i*v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq.2 i) (hq.1.1 _)
    _ = _ := by rw [←Finset.sum_mul,hq.1.2,one_mul]
  exact ⟨p,hp.1,fun j => (show 0≤v by linarith).trans (hp.2 j)⟩

/-- Finite minimax yields a variational inequality on each finite family of
test points. Compactness gives the full family, and continuity gives the
diagonal form. -/
theorem compact_monotone_variational {K : Set E} (nonempty : K.Nonempty) (compact : IsCompact K)
    (convex : Convex ℝ K) (F : E → E →L[ℝ] ℝ) (cont : ∀ y, ContinuousOn (fun t => F t y) K)
    (mono : ∀ x∈K, ∀ y∈K, 0≤ (F x x-F x y)+(F y y-F y x)) :
    ∃ x∈K, ∀ y∈K, F x x ≤ F x y := by
  classical
  let S := fun y : K => {x : E | F y x ≤ F y y}
  have closed y : IsClosed (S y) := isClosed_le (F y).continuous continuous_const
  have fin (U : Finset K) : (K ∩ ⋂ i∈U, S i).Nonempty := by
    by_cases hn : U.Nonempty
    · letI : Nonempty U := ⟨⟨hn.choose,hn.choose_spec⟩⟩
      let pt := fun i : U => i.val.val
      let M := fun i j : U => F (pt j) (pt j) - F (pt j) (pt i)
      obtain ⟨p,hp,bound⟩ := finite_diagonal M (fun i j => mono _ j.val.property _ i.val.property)
      let x := ∑ i, p i • pt i
      refine ⟨x,convex.sum_mem (fun i _ => hp.1 i) hp.2 (fun i _ => i.val.property),?_⟩
      simp only [mem_iInter]; intro y hy
      have hb := bound ⟨y,hy⟩
      change F y x ≤ F y y
      simp only [M,pt,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hp.2,one_mul] at hb
      simpa only [x,map_sum,map_smul,smul_eq_mul] using sub_nonneg.mp hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simpa using nonempty
  obtain ⟨x,hx,hm⟩ := compact.inter_iInter_nonempty S closed fin
  have minty (y : E) (hy : y∈K) : F y x ≤ F y y := mem_iInter.mp hm ⟨y,hy⟩
  refine ⟨x,hx,?_⟩
  intro y hy
  let line := fun t : ℝ => (1-t) • x + t • y
  have mline : Continuous line := by dsimp [line]; fun_prop
  have good {t : ℝ} (ht : t∈Icc 0 1) : line t ∈ K :=
    convex hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have tend : Tendsto line (𝓝[>] 0) (𝓝[K] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have eq : line 0=x := by simp [line]
      rw [←eq]; exact mline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with t h₀ h₁
      exact good ⟨h₀.le,h₁.le⟩
  apply le_of_tendsto_of_tendsto ((cont x x hx).tendsto.comp tend) ((cont y x hx).tendsto.comp tend)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with t ht hn
  have comp := minty (line t) (good ⟨ht.le,hn.le⟩)
  change (F (line t)) x ≤ F (line t) y
  have eq : F (line t) (line t) = (1-t)*F (line t) x + t*F (line t) y := by
    conv_lhs => arg 2; unfold line
    simp
  rw [eq] at comp
  by_contra! bad
  nlinarith [mul_pos (show 0<t from ht) (sub_pos.mpr bad)]

end
end GameUniqueness.EquilibriumCertificates
