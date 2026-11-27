import MatrixGames.EquilibriumCertificates.FiniteExperimentBellman
import Mathlib.Analysis.Convex.Topology

/-! # The attainable risk vectors of a finite adaptive experiment -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Set Finset
open scoped BigOperators
noncomputable section
variable {I Q Y X F : Type*} [Fintype Q] [Fintype Y] [Fintype X] [Fintype F]

def attainable (E : Experiment I Q Y X F) (k : ℕ) : Set (I→ℝ) :=
  Set.range (@charge I Q Y X F _ _ _ _ E k)

private def fromSimplex {S : Type*} [Fintype S] (v : stdSimplex ℝ S) : Lottery S :=
  ⟨v.val,v.property.1,v.property.2⟩

private def toSimplex {S : Type*} [Fintype S] (v : Lottery S) : stdSimplex ℝ S :=
  ⟨v.mass,v.nonneg,v.total⟩

private def stepMap (E : Experiment I Q Y X F) (k : ℕ)
    (z : (stdSimplex ℝ (X⊕Q)) × (Q→Y→attainable E k)) (i : I) : ℝ :=
  (∑ x : X,z.1.val (.inl x)*E.reportCharge i x)+
    ∑ q : Q, z.1.val (.inr q)*(E.queryCharge i q+∑ y, (E.observation i q).mass y*(z.2 q y).val i)

theorem attainable_compact (E : Experiment I Q Y X F) (k : ℕ) :
    IsCompact (attainable E k) := by
  classical
  induction k with
  | zero =>
    let f := fun (v : stdSimplex ℝ F) (i : I) => ∑ z, v.val z * E.finalCharge i z
    have cont : Continuous f := by
      apply continuous_pi; intro i
      exact continuous_finset_sum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const
    convert isCompact_range cont using 1
    ext v
    constructor
    · rintro ⟨P,rfl⟩
      cases P with | final μ => exact ⟨toSimplex μ,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨.final (fromSimplex v),rfl⟩
  | succ k ih =>
    haveI : CompactSpace (attainable E k) := isCompact_iff_compactSpace.mp ih
    have cont : Continuous (stepMap E k) := by
      apply continuous_pi; intro i
      apply Continuous.add
      · exact continuous_finset_sum _ fun x _ => ((continuous_apply (Sum.inl x : X⊕Q)).comp
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const
      · apply continuous_finset_sum; intro q _
        apply Continuous.mul ((continuous_apply (Sum.inr q : X⊕Q)).comp (continuous_subtype_val.comp continuous_fst))
        apply Continuous.add continuous_const
        exact continuous_finset_sum _ fun y _ => continuous_const.mul ((continuous_apply i).comp
          (continuous_subtype_val.comp ((continuous_apply y).comp ((continuous_apply q).comp continuous_snd))))
    convert isCompact_range cont using 1
    ext v
    constructor
    · rintro ⟨P,rfl⟩
      cases P with
      | step μ next =>
        refine ⟨⟨toSimplex μ,fun q y => ⟨charge E (next q y),next q y,rfl⟩⟩,?_⟩
        funext i
        simp [stepMap,charge,Fintype.sum_sum_type,toSimplex]
    · rintro ⟨⟨μ,next⟩,rfl⟩
      choose child eq using fun q y => (next q y).property
      refine ⟨.step (fromSimplex μ) child,?_⟩
      funext i
      simp only [stepMap,fromSimplex,charge,Fintype.sum_sum_type,eq]

private def mixLottery {S : Type*} [Fintype S] (μ ν : Lottery S) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (tot : a+b=1) : Lottery S where
  mass s := a*μ.mass s+b*ν.mass s
  nonneg s := add_nonneg (mul_nonneg ha (μ.nonneg s)) (mul_nonneg hb (ν.nonneg s))
  total := by rw [sum_add_distrib,←mul_sum,←mul_sum,μ.total,ν.total,mul_one,mul_one,tot]

/-- Randomizing before observing the data can also be expressed by
environment-independent behavior at every public history. -/
theorem charge_mixture (E : Experiment I Q Y X F) (k : ℕ)
    (P R : Policy Q Y X F k) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (tot : a+b=1) :
    ∃ T : Policy Q Y X F k, ∀ i, charge E T i=a*charge E P i+b*charge E R i := by
  classical
  induction k generalizing a b with
  | zero =>
    cases P with | final μ =>
      cases R with | final ν =>
        refine ⟨.final (mixLottery μ ν ha hb tot),?_⟩
        intro i
        simp only [charge,mixLottery,mul_sum,←sum_add_distrib]
        apply sum_congr rfl; intro s _; ring
  | succ k ih =>
    cases P with | step μ p =>
      cases R with | step ν r =>
        have children (q : Q) (y : Y) :
            ∃ T : Policy Q Y X F k, ∀ i,
              (a*μ.mass (.inr q)+b*ν.mass (.inr q))*charge E T i =
                (a*μ.mass (.inr q))*charge E (p q y) i+(b*ν.mass (.inr q))*charge E (r q y) i := by
          let u := a*μ.mass (.inr q)
          let v := b*ν.mass (.inr q)
          have hu : 0≤u := mul_nonneg ha (μ.nonneg _)
          have hv : 0≤v := mul_nonneg hb (ν.nonneg _)
          rcases (add_nonneg hu hv).eq_or_lt with zero|pos
          · have eu : u=0 := by linarith
            have ev : v=0 := by linarith
            exact ⟨p q y,fun i => by change (u+v)*_=u*_+v*_; simp [eu,ev]⟩
          · obtain ⟨T,ht⟩ := ih (p q y) (r q y) (div_nonneg hu pos.le) (div_nonneg hv pos.le)
              (by rw [←add_div,div_self pos.ne'])
            refine ⟨T,fun i => ?_⟩
            change (u+v)*_=u*_+v*_
            rw [ht]; field_simp
        choose next eq using children
        refine ⟨.step (mixLottery μ ν ha hb tot) next,?_⟩
        intro i
        simp only [charge,mixLottery,mul_sum,←sum_add_distrib]
        apply sum_congr rfl; intro z _
        cases z with
        | inl x => dsimp; ring
        | inr q =>
          dsimp only
          simp only [mul_add,mul_sum,add_mul,mul_assoc,←sum_add_distrib]
          have hh : ∀ y : Y, (E.observation i q).mass y*((a*μ.mass (.inr q)+b*ν.mass (.inr q))*charge E (next q y) i) =
             (E.observation i q).mass y*((a*μ.mass (.inr q))*charge E (p q y) i+(b*ν.mass (.inr q))*charge E (r q y) i) :=
            fun y => congrArg ((E.observation i q).mass y*·) (eq q y i)
          have hs := Finset.sum_congr (show (univ : Finset Y)=(univ : Finset Y) from rfl) (fun y _ => hh y)
          simp only [add_mul,mul_add,sum_add_distrib] at hs ⊢
          ring_nf at hs ⊢
          simp only [mul_left_comm,mul_comm,mul_assoc] at hs ⊢
          linarith only [hs]

theorem attainable_convex (E : Experiment I Q Y X F) (k : ℕ) :
    Convex ℝ (attainable E k) := by
  rintro _ ⟨P,rfl⟩ _ ⟨R,rfl⟩ a b ha hb tot
  obtain ⟨T,ht⟩ := charge_mixture E k P R ha hb tot
  exact ⟨T,funext ht⟩

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
