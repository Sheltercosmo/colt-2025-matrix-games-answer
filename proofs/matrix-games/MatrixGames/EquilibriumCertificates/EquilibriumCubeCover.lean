import MatrixGames.EquilibriumCertificates.PayoffCubeFaces

/-! # A cube of matrices admits a small list of approximate equilibria -/
namespace GameUniqueness.EquilibriumCertificates.CubeCover
open Set
open scoped BigOperators
noncomputable section
variable {n m : ℕ} {A B : Fin n→Fin m→ℝ} {r e v w : ℝ}

theorem baseline_upper (A : Fin n→Fin m→ℝ) {p : Fin n→ℝ} (q : Fin m→ℝ)
    (hp : IsStrategy p) {u : ℝ} (upper : ∀ i, rowPay A q i ≤ u) : baseline A p q≤u := calc
  _ ≤ ∑ i,p i*u := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hp.1 i)
  _ = _ := by rw [←Finset.sum_mul,hp.2,one_mul]

theorem baseline_lower (A : Fin n→Fin m→ℝ) (p : Fin n→ℝ) {q : Fin m→ℝ}
    (hq : IsStrategy q) {u : ℝ} (lower : ∀ j, u ≤ colPay A p j) : u≤baseline A p q := by
  rw [baseline,expectedPay_comm]
  calc _ = ∑ j, u*q j := by rw [←Finset.mul_sum,hq.2,mul_one]
       _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (lower j) (hq.1 j)

variable [NeZero n] [NeZero m]

theorem value_close (close : ∀ i j, |B i j-A i j|≤r) : |Selector.v B-Selector.v A|≤r := by
  have one (X Y : Fin n→Fin m→ℝ) (xy : ∀ i j, |X i j-Y i j|≤r) : Selector.v X≤Selector.v Y+r := by
    obtain ⟨hX,_⟩ := Selector.optimal X
    obtain ⟨_,hY⟩ := Selector.optimal Y
    refine (baseline_lower X _ hY.1 hX.2).trans (baseline_upper X _ hX.1 (fun i => ?_))
    linarith [(abs_le.mp (row_shift hY.1 xy i)).2,hY.2 i]
  exact abs_le.mpr ⟨by linarith [one A B (fun i j => (abs_sub_comm _ _).le.trans (close i j))],
    by linarith [one B A close]⟩

theorem sparse_column (B : Fin n→Fin m→ℝ) :
    ∃ q, ColOptimalAt B (Selector.v B) q ∧ (support q).card≤min n m := by
  classical
  obtain ⟨p,c⟩ := Selector.optimal B
  obtain ⟨q,hq⟩ := exists_col_vertex ⟨_,c⟩
  obtain ⟨I,eq,_,_⟩ := optimal_vertex_is_candidate p hq
  refine ⟨q,hq.1,le_min ?_ ?_⟩
  · simpa [←eq] using Finset.card_le_univ I
  · simpa using Finset.card_le_univ (support q)

def oneSideCount (n m : ℕ) (r e : ℝ) : ℝ :=
  (2:ℝ)^(n+m)*(1+3*(((m:ℝ)+6)*r)/e)^(min n m-1)

/-- The list for the minimizing player applies simultaneously to all matrices
in the cube. Its size has the dimension of one sparse simplex face. -/
theorem column_list (A : Fin n→Fin m→ℝ) (hr : 0<r) (he : 0<e) :
    ∃ G : Finset (Fin m→ℝ), (G.card:ℝ)≤oneSideCount n m r e ∧
      ∀ B : Fin n→Fin m→ℝ, (∀ i j, |B i j-A i j|≤r) →
        ∃ q∈G, IsStrategy q ∧ ∀ i, rowPay B q i≤Selector.v B+2*e := by
  classical
  let v := Selector.v A
  let D := 1+3*(((m:ℝ)+6)*r)/e
  choose family sub bound net using fun (S : Finset (Fin m)) (U : Finset (Fin n)) =>
    face_net (A:=A) (v:=v) hr.le he S U
  let G (a : Finset (Fin m) × Finset (Fin n)) := if a.1.card ≤ min n m then family a.1 a.2 else ∅
  have gcard (a : Finset (Fin m) × Finset (Fin n)) : ((G a).card:ℝ)≤D^(min n m-1) := by
    by_cases small : a.1.card≤min n m
    · rw [show G a=family a.1 a.2 by simp only [G,if_pos small]]
      exact (bound ..).trans (pow_le_pow_right₀ (by linarith [show 0≤3*(((m:ℝ)+6)*r)/e by positivity])
        (Nat.sub_le_sub_right small 1))
    · simp only [G,if_neg small,Finset.card_empty,Nat.cast_zero]; dsimp [D]; positivity
  refine ⟨Finset.univ.biUnion G,?_,?_⟩
  · have cc := Finset.card_biUnion_le (s:=Finset.univ) (t:=G)
    have re : (((Finset.univ.biUnion G).card):ℝ) ≤ ∑ a, ((G a).card:ℝ) := by exact_mod_cast cc
    apply re.trans
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => gcard a)).trans_eq ?_
    simp [oneSideCount,D,pow_add,mul_comm,mul_left_comm,mul_assoc]
  · intro B close
    obtain ⟨q,hq,sz⟩ := sparse_column B
    let U := Finset.univ.filter fun i => v-4*r≤rowPay A q i
    have vw := value_close close
    have inface : q ∈ face A r v (support q) U := by
      refine ⟨hq.1,fun j out => le_antisymm (le_of_not_gt (fun pos =>
        out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩))) (hq.1.1 _),?_,?_⟩
      · intro i hi
        refine ⟨(Finset.mem_filter.mp hi).2,?_⟩
        dsimp [v]; linarith [(abs_le.mp (row_shift hq.1 close i)).1,hq.2 i,(abs_le.mp vw).2]
      · intro i hi; exact le_of_not_ge fun lo => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo⟩)
    obtain ⟨t,ht,near⟩ := net (support q) U q inface
    have tin := sub (support q) U ht
    refine ⟨t,Finset.mem_biUnion.mpr ⟨(support q,U),Finset.mem_univ _,by simpa only [G,if_pos sz] using ht⟩,
      tin.1,fun i => transfer hr he.le vw close hq tin near i⟩


theorem value_dual (B : Fin n→Fin m→ℝ) : Selector.v (dual B) = -Selector.v B := by
  obtain ⟨p,q⟩ := Selector.optimal B
  obtain ⟨x,y⟩ := Selector.optimal (dual B)
  refine saddle_value_unique (p':=Selector.q B) x y ?_ ((colOptimalAt_dual B _ _).mpr p)
  refine ⟨q.1,fun i => ?_⟩
  simpa [colPay,rowPay,dual,mul_comm,Finset.sum_neg_distrib] using neg_le_neg (q.2 i)

/-- Every payoff cube has a single finite equilibrium list. Its cardinality
is uniform in the center, even when that matrix has arbitrary large entries. -/
theorem equilibrium_list (A : Fin n→Fin m→ℝ) (hr : 0<r) (he : 0<e) :
    ∃ G : Finset ((Fin n→ℝ)×(Fin m→ℝ)),
      (G.card:ℝ) ≤ oneSideCount m n r (e/4)*oneSideCount n m r (e/4) ∧
      ∀ B : Fin n→Fin m→ℝ, (∀ i j, |B i j-A i j|≤r) →
        ∃ z∈G, Good B e z.1 z.2 := by
  classical
  obtain ⟨Q,qq,qok⟩ := column_list A hr (show 0<e/4 by positivity)
  obtain ⟨P,pp,pok⟩ := column_list (dual A) hr (show 0<e/4 by positivity)
  refine ⟨P×ˢQ,?_,?_⟩
  · rw [Finset.card_product,Nat.cast_mul]
    exact mul_le_mul pp qq (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans pp)
  · intro B close
    obtain ⟨q,hQ,hq,up⟩ := qok B close
    obtain ⟨p,hP,hp,down⟩ := pok (dual B) (fun j i => by
      change |-B i j - -A i j|≤r
      rw [show -B i j - -A i j = -(B i j-A i j) by ring,abs_neg]
      exact close i j)
    have lo (j : Fin m) : Selector.v B-2*(e/4)≤colPay B p j := by
      have a := down j; rw [value_dual,rowPay_dual] at a; linarith
    refine ⟨(p,q),Finset.mem_product.mpr ⟨hP,hQ⟩,hp,hq,fun i => ?_,fun j => ?_⟩
    · linarith [up i,baseline_lower B p hq lo]
    · linarith [lo j,baseline_upper B q hp up]

/-- The entropy exponent is twice the affine dimension of the smaller simplex. -/
theorem polynomial_equilibrium_list (n m : ℕ) [NeZero n] [NeZero m] :
    ∃ K : ℝ, 0<K ∧ ∀ (A : Fin n→Fin m→ℝ) (r ε : ℝ), 0<ε → ε≤r →
      ∃ G : Finset ((Fin n→ℝ)×(Fin m→ℝ)), (G.card:ℝ)≤K*(r/ε)^(2*(min n m-1)) ∧
        ∀ B : Fin n→Fin m→ℝ, (∀ i j, |B i j-A i j|≤r) → ∃ z∈G, Good B ε z.1 z.2 := by
  let d := min n m-1
  let factor (j k : ℕ) := (2:ℝ)^(j+k)*(1+12*((k:ℝ)+6))^d
  refine ⟨factor m n*factor n m,by dsimp [factor]; positivity,?_⟩
  intro A r ε he er
  have hr := he.trans_le er
  have one : 1≤r/ε := (one_le_div he).mpr er
  have bound (j k : ℕ) (sz : min j k-1=d) : oneSideCount j k r (ε/4)≤factor j k*(r/ε)^d := by
    have base : 1+3*(((k:ℝ)+6)*r)/(ε/4)≤(1+12*((k:ℝ)+6))*(r/ε) := by
      have eq : 3*(((k:ℝ)+6)*r)/(ε/4) = 12*((k:ℝ)+6)*(r/ε) := by ring
      rw [eq,add_mul,one_mul]; linarith
    unfold oneSideCount factor
    rw [sz,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base d) (by positivity)
  obtain ⟨G,card,valid⟩ := equilibrium_list A hr he
  refine ⟨G,card.trans ?_,valid⟩
  have x := bound m n (by simp [d,min_comm]); have y := bound n m rfl
  refine (mul_le_mul x y (by unfold oneSideCount; positivity) (by dsimp [factor]; positivity)).trans_eq ?_
  rw [two_mul,pow_add]; ring

end
end GameUniqueness.EquilibriumCertificates.CubeCover

