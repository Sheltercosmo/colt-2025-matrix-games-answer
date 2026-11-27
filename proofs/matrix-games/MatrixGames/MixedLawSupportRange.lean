import MatrixGames.MixedLawExponentialUniqueness
import MatrixGames.SmallSupportConstraintSurplus
import MatrixGames.AttainedSupportRange

/-! For any positive atomless component, the actual support sizes of all
optimal strategies of either player fit in a random interval of bounded
integer width, except with exponentially small probability. -/
namespace GameUniqueness.MixedSupportRange
open MeasureTheory Set AtomicBridge SupportRange
open scoped ENNReal

private theorem col_gap {N G : ℕ} {A : Fin N → Fin N → ℝ} {a v : ℝ} {p q}
    (good : A ∉ largeGap N G a) (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q)
    (ht : a*N ≤ ((tightRows A v q).card:ℝ)) : (tightRows A v q).card ≤ (support q).card+G := by
  obtain ⟨z,hz,h₁,h₂⟩ := TightFace.col_vertex_of_face hq
  have l := Finset.card_le_card h₁
  have r := Finset.card_le_card h₂
  have s : (tightRows A v z).card ≤ (support z).card+G := le_of_not_gt (fun h =>
    good ⟨v,p,z,hp,hz,h,ht.trans (Nat.cast_le.mpr l)⟩)
  omega

private theorem row_gap {N G : ℕ} {A : Fin N → Fin N → ℝ} {a v : ℝ} {p q}
    (good : dual A ∉ largeGap N G a) (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q)
    (ht : a*N ≤ ((tightCols A v p).card:ℝ)) : (tightCols A v p).card ≤ (support p).card+G := by
  have hd : RowOptimalAt (dual A) (-v) q := ⟨hq.1,fun i => by
    simpa [colPay,rowPay,dual,mul_comm,Finset.sum_neg_distrib] using neg_le_neg (hq.2 i)⟩
  simpa only [tightRows_dual] using col_gap good hd ((colOptimalAt_dual A v p).mpr hp)
    (by simpa only [tightRows_dual] using ht)

theorem width_on_witness {N G : ℕ} [Nonempty (Fin N)] {a b : ℝ} {z : Board N}
    (margin : (G:ℝ) ≤ (b-a)*N) (hab : a ≤ b) (hw : z ∈ TightFace.witness N ⌈b*N⌉₊)
    (cgood : (fun i j => z (i,j)) ∉ largeGap N G a)
    (rgood : dual (fun i j => z (i,j)) ∉ largeGap N G a) :
    largest z ≤ smallest z + 2*G := by
  let A := fun i j => z (i,j)
  obtain ⟨v,p,q,hp,hq,ht,hs⟩ := hw
  have t : b*N ≤ ((tightRows A v q).card:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have s : b*N ≤ ((tightCols A v p).card:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hs)
  have ab := mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg N)
  have gr := col_gap cgood hp hq (ab.trans t)
  have gc := row_gap rgood hp hq (ab.trans s)
  have pr : a*N ≤ ((support p).card:ℝ) := by
    have h : ((tightCols A v p).card:ℝ) ≤ (support p).card+G := by exact_mod_cast gc
    linarith only [h,s,margin]
  have qr : a*N ≤ ((support q).card:ℝ) := by
    have h : ((tightRows A v q).card:ℝ) ≤ (support q).card+G := by exact_mod_cast gr
    linarith only [h,t,margin]
  apply width_of_surplus z G v p q hp hq
  · intro y hy
    exact row_gap rgood hy hq (qr.trans (Nat.cast_le.mpr (Finset.card_le_card (complementary_slackness hy hq).2)))
  · intro y hy
    exact col_gap cgood hp hy (pr.trans (Nat.cast_le.mpr (Finset.card_le_card (complementary_slackness hp hy).1)))

theorem exponential_width (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) :
    ∃ M : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ,
      (Measure.pi (fun _ : Fin (n+1) × Fin (n+1) => μ)).real
        {z | smallest z + M < largest z} ≤ C*Real.exp (-c*(n+1)) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show (atomMass μ).toReal/2 < 1/2 by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨G,c,hc,H⟩ := large_gap_exponential μ sym a ha hd
  let d := (1/2-b)^2/16
  have hd' : 0 < d := div_pos (sq_pos_of_pos (sub_pos.mpr hb')) (by norm_num)
  let M := 2*G+⌈(G:ℝ)/(b-a)⌉₊
  have h₀ : 0 < b := (div_nonneg ENNReal.toReal_nonneg (by norm_num)).trans_lt (ha.trans hb)
  refine ⟨M,min c d,lt_min hc hd',4*Real.exp (1/4)+6,by positivity,?_⟩
  intro n
  let N := n+1
  let W := TightFace.witness N ⌈b*N⌉₊
  let S : Set (Board N) := {z | smallest z+M < largest z}
  have sub (z : Board N) (hw : z ∈ W) (hg : (fun i j => z (i,j)) ∉ largeGap N G a)
      (hr : dual (fun i j => z (i,j)) ∉ largeGap N G a) : z ∉ S := by
    by_cases m : (G:ℝ) ≤ (b-a)*N
    · have h := width_on_witness m hb.le hw hg hr
      change ¬ smallest z+M < largest z
      dsimp [M]; omega
    · have hN : (N:ℝ) ≤ (G:ℝ)/(b-a) := (le_div_iff₀ (sub_pos.mpr hb)).mpr
        (le_of_lt (by simpa [mul_comm] using lt_of_not_ge m))
      have h : N ≤ ⌈(G:ℝ)/(b-a)⌉₊ := Nat.cast_le.mp (hN.trans (Nat.le_ceil _))
      have h' := size_le (endpoints_attained z).2
      change ¬ smallest z+M < largest z
      dsimp [M]; omega
  have hB := MixedUniqueness.two_sided_bound μ sym N S W (largeGap N G a) sub
  have hW := SmoothedTightWitness.iid_tight_witness μ sym N (Nat.succ_pos n) b h₀ hb'
  apply hB.trans
  apply (add_le_add hW (mul_le_mul_of_nonneg_left (H n) zero_le_two)).trans
  let w := Real.exp (-min c d*(N:ℝ))
  have e1 : Real.exp (1/4-(N:ℝ)*(1/2-b)^2/16) ≤ Real.exp (1/4)*w := by
    rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right c d) (Nat.cast_nonneg N)
    dsimp [d] at h; linarith
  have e2 : Real.exp (-c*((n:ℝ)+1)) ≤ w := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left c d) (Nat.cast_nonneg N)
    dsimp [N] at h ⊢; push_cast at h ⊢; linarith
  rw [show Real.exp (-min c d*((n:ℝ)+1))=w by simp [w,N]]
  linarith

end GameUniqueness.MixedSupportRange
