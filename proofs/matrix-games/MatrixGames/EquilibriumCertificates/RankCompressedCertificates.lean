import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem
import MatrixGames.EquilibriumCertificates.ScoreTrimming
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Matrix.Rank

/-! # Compression of equilibrium certificates to the payoff rank -/
namespace GameUniqueness.EquilibriumCertificates
open Set Module
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {I R C V : Type*} [Fintype I] [Fintype R] [Fintype C]

/-- Carathéodory compression with the original action labels, preserving every
feature average. Duplicate feature vectors are allowed. -/
private theorem compress_features [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : I → V) (p : I → ℝ) (hp : IsStrategy p) :
    ∃ q : I → ℝ, IsStrategy q ∧ (support q).card ≤ finrank ℝ V+1 ∧
      ∑ i, q i • f i = ∑ i, p i • f i := by
  classical
  let x := ∑ i, p i • f i
  have hx : x ∈ convexHull ℝ (range f) := mem_convexHull_of_exists_fintype p f hp.1 hp.2
    (fun i => mem_range_self i) rfl
  obtain ⟨κ,hκ,z,w,sub,ind,pos,total,rep⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype κ := hκ
  have pick j : ∃ i, f i=z j := sub (mem_range_self j)
  choose g hg using pick
  let q := fun i => ∑ j, if g j=i then w j else 0
  have finite : support q ⊆ Finset.univ.image g := by
    intro i hi
    by_contra hn
    have none j : g j≠i := fun e => hn (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
    have hh : 0<q i := (Finset.mem_filter.mp hi).2
    simp [q,none] at hh
  have cs : Fintype.card κ ≤ finrank ℝ V+1 := ind.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  refine ⟨q,⟨fun i => Finset.sum_nonneg fun _ _ => by split <;> first | exact (pos _).le | exact le_rfl,?_⟩,?_,?_⟩
  · unfold q
    rw [Finset.sum_comm]; simpa using total
  · exact (Finset.card_le_card finite).trans (Finset.card_image_le.trans cs)
  · unfold q
    simp_rw [Finset.sum_smul,ite_smul,zero_smul]
    rw [Finset.sum_comm]
    simpa [hg] using rep

private theorem strategy_le_one {p : I → ℝ} (hp : IsStrategy p) (i : I) : p i≤1 := by
  rw [←hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

/-- Compress the strategy while preserving its entire payoff vector and the
weight of its unique coordinate above one half, when such a coordinate exists. -/
theorem compress_payoff_strategy (A : Matrix I C ℝ) (p : I → ℝ) (hp : IsStrategy p) :
    ∃ q : I → ℝ, IsStrategy q ∧ (support q).card≤A.rank+2 ∧
      (∀ j, colPay A q j=colPay A p j) ∧ ∀ i, 1/2<p i → q i=p i := by
  classical
  let K := Submodule.span ℝ (range fun i => A i)
  let row (i : I) : K := ⟨A i,Submodule.subset_span (mem_range_self i)⟩
  let tag (i : I) : ℝ := if 1/2<p i then 1 else 0
  let f i := (row i,tag i)
  obtain ⟨q,hq,hk,eq⟩ := compress_features f p hp
  have dim : finrank ℝ K = A.rank := by
    rw [←Matrix.rank_transpose A,Matrix.rank_eq_finrank_span_cols]; rfl
  have index : finrank ℝ (K × ℝ) + 1 = A.rank+2 := by
    rw [Module.finrank_prod,dim]; simp
  refine ⟨q,hq,hk.trans_eq index,?_,?_⟩
  · intro j
    have e := congrArg (fun y : K × ℝ => y.1.val j) eq
    simpa [f,row,Prod.fst_sum,Finset.sum_apply, colPay] using e
  · intro i hi
    have e := congrArg Prod.snd eq
    have hx (k : I) : tag k = if k=i then 1 else 0 := by
      by_cases h : k=i
      · subst k; simp only [tag,if_pos hi,if_pos rfl,ite_true]
      · simp only [tag,if_neg h,if_neg (show ¬1/2<p k from fun hh => h (heavy_unique hp hh hi))]
    simpa [f,Prod.snd_sum,hx,mul_ite] using e

omit [Fintype I] in
private theorem compressed_lt_one {p q : I → ℝ}
    (protect : ∀ i, 1/2<p i → q i=p i) {i : I} (hi : q i<1) : p i<1 := by
  by_cases h : 1/2 < p i
  · rwa [protect i h] at hi
  · linarith [le_of_not_gt h]

private theorem compressed_mass {p q : I → ℝ} (hq : IsStrategy q)
    (protect : ∀ i, 1/2<p i → q i=p i) (d : I → ℝ) :
    (∑ i, if q i<1 then (1-q i)^2/(d i)^2 else 0) ≤
    4*∑ i, if p i<1 then (1-p i)^2/(d i)^2 else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  by_cases hj : q i<1
  · have hi := compressed_lt_one protect hj
    rw [if_pos hj,if_pos hi,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases heavy : 1/2<p i
    · rw [protect i heavy]; nlinarith [sq_nonneg (1-p i)]
    · have hq1 := strategy_le_one hq i
      have ha : 1-q i ≤ 2*(1-p i) := by linarith [le_of_not_gt heavy,hq.1 i]
      have sq := pow_le_pow_left₀ (sub_nonneg.mpr hq1) ha 2
      nlinarith
  · rw [if_neg hj]; split <;> positivity

private theorem count_upper (n m a b r : ℕ) (ha : a≤n) (hb : b≤m) (h₁ : a≤r) (h₂ : b≤r) :
    cellCount n m a b ≤ min (n*m) (r*(n+m)) := by
  unfold cellCount
  apply le_min
  · calc
      _ ≤ m*a+(n-a)*m := Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
      _ = (a+(n-a))*m := by ring
      _ = _ := by rw [Nat.add_sub_of_le ha]
  · calc
      _ ≤ m*r+n*r := Nat.add_le_add (Nat.mul_le_mul_left m h₁) (Nat.mul_le_mul (Nat.sub_le _ _) h₂)
      _ = _ := by ring

/-- Every strict candidate has a rank-sparse replacement. Its entire raw
regret vector is preserved and its continuous precision cost grows by at most four. -/
theorem rank_compress_certificate (A : Matrix R C ℝ) {ε : ℝ} (η : ℝ) (x : StrictAnswer A ε) :
    ∃ y : StrictAnswer A ε,
      footprint y ≤ min (Fintype.card R*Fintype.card C) ((A.rank+2)*(Fintype.card R+Fintype.card C)) ∧
      precision η y ≤ 4*precision η x := by
  classical
  obtain ⟨p,hp,pc,payp,heavyP⟩ := compress_payoff_strategy A x.p x.rowStrategy
  obtain ⟨q,hq,qc,payq,heavyQ⟩ := compress_payoff_strategy A.transpose x.q x.colStrategy
  rw [Matrix.rank_transpose] at qc
  have rq i : rowPay A q i = rowPay A x.q i := by
    simpa only [rowPay,colPay,Matrix.transpose_apply, mul_comm (q _) _,mul_comm (x.q _) _] using payq i
  have bl : baseline A p q = baseline A x.p x.q := by
    unfold baseline
    simp_rw [rq]
    rw [expectedPay_comm A p x.q,expectedPay_comm A x.p x.q]
    simp_rw [payp]
  have rs i : rowSlack A ε p q i = rowSlack A ε x.p x.q i := by rw [rowSlack,rowSlack,bl,rq]
  have cs j : colSlack A ε p q j = colSlack A ε x.p x.q j := by rw [colSlack,colSlack,bl,payp]
  let y : StrictAnswer A ε := ⟨p,q,hp,hq,fun i hi => (rs i).symm ▸ x.rowStrict i (compressed_lt_one heavyP hi),
    fun j hj => (cs j).symm ▸ x.colStrict j (compressed_lt_one heavyQ hj)⟩
  refine ⟨y,count_upper _ _ _ _ _ (Finset.card_le_univ _) (Finset.card_le_univ _) pc qc,?_⟩
  have hR := compressed_mass hp heavyP (rowSlack A ε x.p x.q)
  have hC := compressed_mass hq heavyQ (colSlack A ε x.p x.q)
  unfold precision
  simp only [y,rs,cs]
  rw [←show ENNReal.ofReal (4:ℝ)=4 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm (4:ℝ) (η^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg η)
  rw [mul_add]
  exact add_le_add hR hC

def minimumPrecision (A : Matrix R C ℝ) (ε η : ℝ) : ℝ≥0∞ :=
  ⨅ x : StrictAnswer A ε, precision η x

private theorem support_card_positive {p : I → ℝ} (hp : IsStrategy p) : 1≤(support p).card := by
  classical
  apply Finset.card_pos.mpr
  by_contra! hn
  have h i : p i=0 := le_antisymm (le_of_not_gt fun g => hn ⟨i,by simpa [support] using g⟩) (hp.1 i)
  have eq := hp.2; simp [h] at eq

theorem rank_certificate_bounds (A : Matrix R C ℝ) (ε η : ℝ) {L : ℝ≥0∞}
    (hL : L≠0) (hf : L≠⊤) :
    let n := Fintype.card R
    let m := Fintype.card C
    let H := minimumPrecision A ε η
    (cellCount n m 1 1 : ℝ≥0∞) + L*H ≤ certificateEnvelope A ε η L ∧
    certificateEnvelope A ε η L ≤ (min (n*m) ((A.rank+2)*(n+m)) : ℕ) + (4*L)*H := by
  constructor
  · apply le_iInf; intro x
    refine add_le_add ?_ (mul_le_mul_left' (iInf_le _ x) L)
    exact_mod_cast cellCount_mono (support_card_positive x.rowStrategy) (support_card_positive x.colStrategy)
      (Finset.card_le_univ _) (Finset.card_le_univ _)
  · dsimp only
    unfold minimumPrecision
    rw [ENNReal.mul_iInf_of_ne (mul_ne_zero (by norm_num) hL) (ENNReal.mul_ne_top (by norm_num) hf), ENNReal.add_iInf]
    apply le_iInf; intro x
    obtain ⟨y,hk,hp⟩ := rank_compress_certificate A η x
    refine (iInf_le (fun z : StrictAnswer A ε => (footprint z:ℝ≥0∞)+L*precision η z) y).trans ?_
    refine add_le_add (by exact_mod_cast hk) ((mul_le_mul_left' hp L).trans_eq ?_)
    rw [←mul_assoc, mul_comm L]

/-- The lower expression determines every uniformly bounded rank family up to
rank-dependent constants, with no restriction on the aspect ratio. -/
theorem rank_pointwise_bounds {n m : ℕ} [Nontrivial (Fin n)] [Nontrivial (Fin m)] [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℝ) {c : ℝ≥0} (hc : 0<c) {ε δ : ℝ}
    (hε : 0<ε) (hδ : 0<δ) (small : δ≤1/10) :
    let L := ENNReal.ofReal (Real.log (1/δ))
    let H := minimumPrecision A ε (Real.sqrt c)
    ((n+m-1:ℕ):ℝ≥0∞) + L*H ≤ ENNReal.ofReal AdaptiveExperiment.extractionConstant *
      AdaptiveExperiment.pointwise A c ε δ ∧
    AdaptiveExperiment.pointwise A c ε δ ≤
      27648*((min (n*m) ((A.rank+2)*(n+m)) : ℕ) + (4*L)*H) := by
  let L := ENNReal.ofReal (Real.log (1/δ))
  have pos : 0<L := ENNReal.ofReal_pos.mpr (Real.log_pos ((one_lt_div hδ).mpr (by linarith)))
  have geom := rank_certificate_bounds A ε (Real.sqrt c) pos.ne' ENNReal.ofReal_ne_top
  have main := AdaptiveExperiment.pointwise_certificate_bounds A hc hε hδ small
  have k : cellCount n m 1 1 = n+m-1 := by simp [cellCount]; have := NeZero.pos n; omega
  simp only [Fintype.card_fin,k] at geom
  exact ⟨geom.1.trans main.1,main.2.trans (mul_le_mul_left' geom.2 _)⟩

end
end GameUniqueness.EquilibriumCertificates
