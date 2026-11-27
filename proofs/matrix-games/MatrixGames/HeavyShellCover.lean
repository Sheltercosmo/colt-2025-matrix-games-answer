import MatrixGames.DiagonallyScaledCovers
import MatrixGames.DilationProfiles
import MatrixGames.DyadicShellExclusion

/-! Fixed-mask small-ball estimates under one data-dependent diagonal
regularization of the entire board. All nets used in probability estimates
are deterministic for a fixed profile, support, and lattice shell. -/
namespace GameUniqueness.HeavyShellCover
open MeasureTheory ProbabilityTheory Set Finset Real ActualDeletion ActualSupport
open LatticeShellProbability FairLatticeAnticoncentration WeightedChar
open scoped BigOperators

def regular {N : ℕ} (A : Flat N N) (M : ℝ) (m : Fin N → ℕ) : Prop :=
  ∀ s, ∀ I J : Fin s ↪ Fin N, ∀ x : E s, (∑ i, |pay A I J x i|) ≤
    M*N*‖DiagonalCover.dilate (fun j => (m (J j):ℝ)) x‖

def good (N : ℕ) (M G : ℝ) : Set (Flat N N) := {A |
  ∃ m : Fin N → ℕ, (∀ j, 0<m j) ∧ (∏ j, (m j:ℝ)) ≤ G^N ∧ regular A M m}

private theorem fixed_profile (μ : Measure ℝ) [IsProbabilityMeasure μ] {N k : ℕ} (hk : 0<k)
    (I J : Fin (k+1) ↪ Fin N) (m : Fin N → ℕ) (hm : ∀ j, 0<m j) {M G γ α D r θ : ℝ}
    (hM : 0≤M) (budget : (∏ j, (m j:ℝ))≤G^N) (hD : 0<D) (ha : 0≤α) (ha' : α≤D)
    (hr : 0<r) (hθ : 0≤θ) (rad : M*N*(4*α/D)≤(k+1:ℕ)*r)
    (hit : ∀ x ∈ @shell (k+1) γ α D, ∀ y : ℝ, (projectionLaw μ (fun i => x i)).real {z | |z-y|≤r}≤θ) :
    (law μ N N).real ({A | regular A M m} ∩ ShellUnion.plain I J γ α D) ≤
      (3*G)^N*((exp 1*(1+3*D/sqrt (k+1:ℕ)))^(k+1)*(128*θ)^k) := by
  classical
  let s := k+1
  let S := @shell s γ α D
  let δ := 4*α/D
  let v := fun j : Fin s => (m (J j):ℝ)
  have hv (j) : 1≤v j := by change (1:ℝ)≤m (J j); exact_mod_cast (show 1≤m (J j) from hm (J j))
  have Mnon : 0≤M*(N:ℝ) := mul_nonneg hM (Nat.cast_nonneg _)
  obtain ⟨T,mem,card,cover⟩ := LatticeShellNet.internal (Nat.succ_pos k) S hD ha ha'
    (fun _ hx => hx.1) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2.2)
  let S' := fun c : E s => {x ∈ S | dist x c ≤ δ}
  have refi (c : E s) : ∃ F : Finset (E s), (F:Set (E s)) ⊆ S ∧
      (F.card:ℝ)≤3^s*∏ j, v j ∧ ∀ x∈S' c, ∃ y∈F, dist (DiagonalCover.dilate v x) (DiagonalCover.dilate v y)≤δ := by
    by_cases hd : 0<δ
    · obtain ⟨F,inside,C,net⟩ := DiagonalCover.internal v hv c (S' c) hd (fun _ h => h.2)
      exact ⟨F,fun _ hx => (inside hx).1,C,net⟩
    · have hδ : δ=0 := le_antisymm (le_of_not_gt hd) (div_nonneg (by positivity) hD.le)
      let F := ({c}:Finset (E s)).filter fun y => y∈S
      refine ⟨F,fun _ hx => (mem_filter.mp hx).2,?_,?_⟩
      · have b : F.card≤1 := (Finset.card_le_card (filter_subset ..)).trans_eq (card_singleton _)
        exact (by exact_mod_cast b : (F.card:ℝ)≤1).trans (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num : (1:ℝ)≤3)) (by simpa using
            (prod_le_prod (fun (_ : Fin s) _ => zero_le_one) (fun j _ => hv j))))
      · intro x hx
        have e : x=c := dist_le_zero.mp (hx.2.trans_eq hδ)
        exact ⟨x,mem_filter.mpr ⟨by simp [e],hx.1⟩,by simp [hδ]⟩
  choose F inside sizes net using refi
  let F' := T.biUnion F
  let U (x : E s) := {A : Flat N N | ∃ y : ℝ, ∑ i, |pay A I J x i-y|≤(s:ℝ)*r}
  have inc : {A | regular A M m} ∩ ShellUnion.plain I J γ α D ⊆ ⋃ x∈F', U x := by
    rintro A ⟨reg,x,hx,y,eq⟩
    obtain ⟨c,hc,near⟩ := cover x hx
    obtain ⟨z,hz,small⟩ := net c x ⟨hx,near⟩
    refine mem_iUnion₂.mpr ⟨z,mem_biUnion.mpr ⟨c,hc,hz⟩,y,?_⟩
    have diff (i) : pay A I J z i-y=pay A I J (z-x) i := by
      rw [←eq i]; simp only [pay,PiLp.sub_apply,sub_mul,Finset.sum_sub_distrib]
    simp_rw [diff]
    have sm : ‖DiagonalCover.dilate v (z-x)‖≤δ := by rwa [map_sub,←dist_eq_norm,dist_comm]
    exact (reg s I J (z-x)).trans ((mul_le_mul_of_nonneg_left sm Mnon).trans rad)
  have bnd := ((measureReal_mono (μ:=law μ N N) inc).trans (measureReal_biUnion_finset_le _ _)).trans
    (sum_le_sum (fun x hx => fixed_center_vector μ hk I J x hr hθ (hit x (by
      obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
      exact inside c hx))))
  rw [sum_const,nsmul_eq_mul] at bnd
  have vbudget : (∏ j, v j)≤G^N := by
    have b := prod_le_prod_of_subset_of_one_le' (f:=m)
      (subset_univ (univ.map J)) (fun j _ _ => hm j)
    simp only [prod_map] at b
    apply le_trans _ budget
    change (∏ j, (m (J j):ℝ))≤_
    exact_mod_cast b
  have sN : s≤N := by simpa using Fintype.card_le_of_embedding I
  have cost : 3^s*(∏ j, v j) ≤ (3*G)^N := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) sN) vbudget
      (prod_nonneg fun j _ => (hv j).trans' zero_le_one) (by positivity)
  have size : (F'.card:ℝ) ≤ T.card*((3*G)^N) := by
    apply (by exact_mod_cast (Finset.card_biUnion_le (s:=T) (t:=F)) :
      (F'.card:ℝ) ≤ ((∑ c∈T,(F c).card):ℕ)).trans
    push_cast
    exact (sum_le_sum fun c _ => (sizes c).trans cost).trans_eq (by simp)
  have weight : 0≤(128*θ)^k := by positivity
  have pcost : 0≤(3*G)^N := (mul_nonneg (by positivity : (0:ℝ)≤3^s) (prod_nonneg fun j _ => (hv j).trans' zero_le_one)).trans cost
  have fin := (mul_le_mul_of_nonneg_right size weight).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right card pcost) weight)
  exact bnd.trans (fin.trans_eq (mul_right_comm .. |>.trans (mul_comm ..)))

theorem fixed_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ M G : ℝ) (hM : 0≤M) (hG : 1≤G) :
    ShellUnion.fixedCost μ γ M ((2*G^2)*(3*G)) (fun N => good N M G) := by
  classical
  intro N k hk I J α D r θ hD ha ha' hr hθ rad hit
  let m := fun (p : Fin N → Fin (⌈G^N⌉₊+1)) (j : Fin N) => (p j).val+1
  let S := ShellUnion.plain I J γ α D
  let F := DilationProfiles.family N G
  have inc : good N M G ∩ S ⊆ ⋃ p∈F, ({A | regular A M (m p)} ∩ S) := by
    rintro A ⟨⟨d,hd,budget,reg⟩,hs⟩
    obtain ⟨p,hp,eq⟩ := DilationProfiles.encode G d hd budget
    exact mem_iUnion₂.mpr ⟨p,hp,(funext eq : m p=d) ▸ reg,hs⟩
  let B := (exp 1*(1+3*D/sqrt (k+1:ℕ)))^(k+1)*(128*θ)^k
  have each (p) (hp : p∈F) : (law μ N N).real ({A | regular A M (m p)} ∩ S) ≤ (3*G)^N*B := by
    have bd := (mem_filter.mp hp).2.2
    apply fixed_profile μ hk I J _ (fun _ => Nat.succ_pos _) hM _ hD ha ha' hr hθ rad hit
    simpa only [m,Nat.cast_add,Nat.cast_succ,Nat.cast_one] using bd
  have h := ((measureReal_mono (μ:=law μ N N) inc).trans (measureReal_biUnion_finset_le _ _)).trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul] at h
  have hB : 0≤B := by dsimp [B]; positivity
  apply h.trans
  have g := mul_le_mul_of_nonneg_right (DilationProfiles.count N G) (mul_nonneg (by positivity : 0≤(3*G)^N) hB)
  exact g.trans_eq (by rw [mul_pow (2*G^2) (3*G),mul_assoc])

end GameUniqueness.HeavyShellCover
