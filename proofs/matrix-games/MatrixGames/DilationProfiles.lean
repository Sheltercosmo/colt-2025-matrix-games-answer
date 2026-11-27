import MatrixGames.LatticeShellNet

/-! Simultaneous counting of all positive integer column dilations with
bounded product. -/
namespace GameUniqueness.DilationProfiles
open Finset Real
open scoped BigOperators

/-- A summable weight for positive integer dilations. -/
private theorem weight_sum (B : ℕ) :
    (∑ i : Fin B, (1/((i.val:ℝ)+1)^2)) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 1/((i:ℝ)+1)^2)]
  suffices ∑ i ∈ range B, (1/((i:ℝ)+1)^2) ≤ (2:ℝ)-2/((B:ℝ)+1) by linarith [show 0≤2/((B:ℝ)+1) by positivity]
  induction B with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    apply (add_le_add_right ih _).trans
    have h : 0 < (k:ℝ)+1 := by positivity
    have j : 0 < (k:ℝ)+1+1 := by positivity
    apply sub_nonneg.mp
    have eqn : (2-2/((k:ℝ)+1+1))-(2-2/((k:ℝ)+1)+1/((k:ℝ)+1)^2)=
        (k:ℝ)/(((k:ℝ)+1)^2*((k:ℝ)+1+1)) := by field_simp; ring
    rw [eqn]
    positivity

noncomputable def family (N : ℕ) (G : ℝ) : Finset (Fin N → Fin (⌈G^N⌉₊+1)) := by
  classical
  exact univ.filter (fun p => (∏ j, ((p j).val+1:ℕ)) ≤ ⌈G^N⌉₊ ∧
    (∏ j, ((p j).val+1:ℝ)) ≤ G^N)

theorem count (N : ℕ) (G : ℝ) :
    ((family N G).card:ℝ) ≤ (2*G^2)^N := by
  classical
  let L := ⌈G^N⌉₊+1
  let f := fun p : Fin N → Fin L => ∏ j, (1/(((p j).val:ℝ)+1)^2)
  have fw (p) (hp : p∈family N G) : 1 ≤ (G^N)^2*f p := by
    have b := (mem_filter.mp hp).2.2
    change (∏ j, ((p j).val+1:ℝ)) ≤ G^N at b
    let m := ∏ j, ((p j).val+1:ℝ)
    have hm : 0<m := prod_pos fun j _ => by positivity
    have eqn : f p=1/m^2 := by simp only [f,m,prod_div_distrib,prod_const_one,prod_pow]
    rw [eqn,mul_one_div]
    exact (one_le_div (sq_pos_of_pos hm)).mpr (pow_le_pow_left₀ hm.le b 2)
  have fi : (∑ p ∈ family N G, f p) ≤ 2^N := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => prod_nonneg fun j _ => by positivity)).trans
    have idn := (Fintype.prod_sum (fun (_ : Fin N) (i : Fin L) => (1/((i.val:ℝ)+1)^2))).symm
    change (∑ p : Fin N → Fin L, ∏ j, (1/(((p j).val:ℝ)+1)^2)) ≤ _
    rw [idn,prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity) (weight_sum L) N
  have total := sum_le_sum fw
  have H := (mul_le_mul_of_nonneg_left fi (sq_nonneg (G^N)))
  simp only [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at total
  exact total.trans (H.trans_eq (by rw [mul_pow,pow_right_comm,mul_comm]))

theorem encode {N : ℕ} (G : ℝ) (m : Fin N → ℕ) (pos : ∀ j, 0<m j)
    (budget : (∏ j, (m j:ℝ))≤G^N) :
    ∃ p∈family N G, ∀ j, (p j).val+1=m j := by
  classical
  have agg : (∏ j, m j) ≤ ⌈G^N⌉₊ := by exact_mod_cast budget.trans (Nat.le_ceil _)
  have each (j) : m j ≤ ⌈G^N⌉₊ := by
    exact (single_le_prod' (f:=m) (fun i _ => pos i) (mem_univ j)).trans agg
  let p : Fin N → Fin (⌈G^N⌉₊+1) := fun j => ⟨m j-1,by have := each j; omega⟩
  have eqn (j) : (p j).val+1=m j := by change m j-1+1=m j; have := pos j; omega
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,eqn⟩
  · simpa only [eqn] using agg
  · simpa only [←Nat.cast_one (R:=ℝ),←Nat.cast_add,eqn] using budget

end GameUniqueness.DilationProfiles
