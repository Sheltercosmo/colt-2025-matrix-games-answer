import MatrixGames.IndependentRowCertificateBounds
import MatrixGames.SaddleUniquenessGeometry
import MatrixGames.FiniteMatrixMinimax
import MatrixGames.AtomicNonuniquenessWitnesses
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Generic real payoffs: the zero locus of a nonzero polynomial has zero
measure under finite products of atomless laws; no density is assumed. -/

open MeasureTheory Set Filter
open scoped BigOperators

namespace GameUniqueness

private theorem ae_eval_ne_zero_fin (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν] :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), MvPolynomial.eval x p ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro p hp
    obtain ⟨a,rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
    have ha : a ≠ 0 := fun h => hp (by simp [h])
    exact ae_of_all _ fun x => by simpa using ha
  | succ n ih =>
    intro p hp
    let P := MvPolynomial.finSuccEquiv ℝ n p
    have hP : P ≠ 0 := by simpa [P] using hp
    have hCoeff := ih P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hP)
    let join : ((Fin n → ℝ) × ℝ) → (Fin (n+1) → ℝ) :=
      fun z => Fin.cons (α := fun _ => ℝ) z.2 z.1
    have hj : Measurable join := by
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa [join] using (measurable_snd : Measurable (@Prod.snd (Fin n → ℝ) ℝ))
      · simpa [join] using (measurable_pi_apply k).comp
          (measurable_fst : Measurable (@Prod.fst (Fin n → ℝ) ℝ))
    have hm : MeasurableSet {z | MvPolynomial.eval (join z) p ≠ 0} :=
      (measurableSet_eq_fun (p.continuous_eval.measurable.comp hj) measurable_const).compl
    have H : ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => ν)).prod ν,
        MvPolynomial.eval (join z) p ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae hm).2
      filter_upwards [hCoeff] with d hd
      let Q := P.map (MvPolynomial.eval d)
      have hQ : Q ≠ 0 := by
        intro h
        have hk := congrArg (fun f : Polynomial ℝ => f.coeff P.natDegree) h
        apply hd
        change MvPolynomial.eval d (P.coeff P.natDegree) = 0
        simpa only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] using hk
      have hroot := (Polynomial.finite_setOf_isRoot hQ).measure_zero ν
      apply (ae_iff).2
      simpa only [not_not, join, MvPolynomial.eval_eq_eval_mv_eval', P, Q,
        Polynomial.IsRoot] using hroot
    have HA := (iid_delete_chart ν (0 : Fin (n+1))).quasiMeasurePreserving.ae H
    filter_upwards [HA] with r hr
    simpa [join, Fin.zero_succAbove, ← Fin.tail_def, Fin.cons_self_tail] using hr

/-- Multivariate polynomial genericity for *any* finite index type. -/
theorem ae_eval_ne_zero {ι : Type*} [Fintype ι] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NoAtoms ν] (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => ν), MvPolynomial.eval x p ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  let q := MvPolynomial.renameEquiv ℝ e p
  have hq : q ≠ 0 := fun h => hp ((MvPolynomial.renameEquiv ℝ e).injective
    (h.trans (map_zero (MvPolynomial.renameEquiv ℝ e)).symm))
  have H := ae_eval_ne_zero_fin ν q hq
  have HH := (measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => ν) e
    ).quasiMeasurePreserving.ae H
  filter_upwards [HH] with x hx
  simpa [q, MvPolynomial.eval_rename, Function.comp_def,
    MeasurableEquiv.piCongrLeft_apply_apply] using hx

/-- A selected square matrix of differences from an extra anchor row is
nonsingular almost surely, even though differences in the same column share
their anchor entry. -/
theorem ae_anchor_det_ne_zero {L T : Type*} [Fintype L] [Fintype T] [DecidableEq T]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (e : (Option T × T) ↪ L) :
    ∀ᵐ z ∂Measure.pi (fun _ : L => ν),
      Matrix.det (fun j k : T => z (e (some j,k)) - z (e (none,k))) ≠ 0 := by
  classical
  let B : Matrix T T (MvPolynomial L ℝ) :=
    fun j k => MvPolynomial.X (e (some j,k)) - MvPolynomial.X (e (none,k))
  let u : L → ℝ := fun l => if ∃ j : T, e (some j,j) = l then 1 else 0
  have hu : (MvPolynomial.eval u).mapMatrix B = 1 := by
    ext j k
    change MvPolynomial.eval u (MvPolynomial.X _ - MvPolynomial.X _) = _
    simp [u, Matrix.one_apply, eq_comm]
  have hn : B.det ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval u) h
    rw [RingHom.map_det, hu, Matrix.det_one, map_zero] at h'
    exact one_ne_zero h'
  filter_upwards [ae_eval_ne_zero ν B.det hn] with z hz
  rw [RingHom.map_det] at hz
  convert hz using 2
  ext j k
  change _ = MvPolynomial.eval z (MvPolynomial.X _ - MvPolynomial.X _)
  simp

/-- Arbitrary fixed subindices, all supports and all equal-payoff rows. -/
theorem ae_affineGeneralPosition {R C L : Type*} [Fintype R] [Fintype C] [Fintype L]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν] (e : (R × C) ↪ L) :
    ∀ᵐ z ∂Measure.pi (fun _ : L => ν),
      AffineGeneralPosition (fun i j => z (e (i,j))) := by
  classical
  unfold AffineGeneralPosition
  apply ae_all_iff.2
  intro I
  apply ae_all_iff.2
  intro J
  by_cases h : J.card < I.card
  · obtain ⟨r,hr⟩ := Function.Embedding.exists_of_card_le_finset
        (β := R) (α := Option J) (s := I) (by simpa using h)
    let c : J ↪ C := Function.Embedding.subtype fun j => j ∈ J
    let f := (r.prodMap c).trans e
    filter_upwards [ae_anchor_det_ne_zero ν f] with z hz
    intro _ x v hx ht j
    let A : R → C → ℝ := fun i j => z (e (i,j))
    let B : Matrix J J ℝ := fun u k => A (r (some u)) k - A (r none) k
    have hB : B.det ≠ 0 := hz
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB))
    have hsum (i : Option J) : ∑ k : J, A (r i) k * x k = v := calc
      _ = ∑ k ∈ J, A (r i) k * x k := by
        rw [← Finset.sum_attach J, Finset.attach_eq_univ]
      _ = rowPay A x (r i) := Finset.sum_subset (Finset.subset_univ _)
        (fun k _ hk => by simp [hx k hk])
      _ = v := ht (r i) (hr ⟨i,rfl⟩)
    have hzero : B.mulVec (fun k : J => x k) = B.mulVec 0 := by
      ext u
      rw [Matrix.mulVec_zero]
      change (∑ k : J, (A (r (some u)) k - A (r none) k) * x k) = 0
      simp only [sub_mul, Finset.sum_sub_distrib, hsum, sub_self]
    by_cases hj : j ∈ J
    · exact congrFun (hinj hzero) ⟨j,hj⟩
    · exact hx j hj
  · exact ae_of_all _ fun _ h' => (h h').elim

theorem affineGeneralPosition_neg {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → ℝ} (h : AffineGeneralPosition A) :
    AffineGeneralPosition (fun i j => -A i j) := by
  intro I J hcard x v hx ht
  apply h I J hcard x (-v) hx
  intro i hi
  have H := ht i hi
  simp only [rowPay, neg_mul, Finset.sum_neg_distrib] at H
  change ∑ j, A i j * x j = -v
  linarith

/-- For the concrete iid law of every entry, both general-position properties
hold simultaneously. At any value attained by both players the full mixed
strategies are unique. The measure is on all label pairs, not a law on bases. -/
theorem iid_atomless_unique_at_saddle {R C : Type*} [Fintype R] [Fintype C]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν] :
    ∀ᵐ z ∂Measure.pi (fun _ : R × C => ν), ∀ v : ℝ,
      (∃ p, RowOptimalAt (fun i j => z (i,j)) v p) →
      (∃ q, ColOptimalAt (fun i j => z (i,j)) v q) →
      BothUniqueAt (fun i j => z (i,j)) v := by
  filter_upwards [ae_affineGeneralPosition ν (Function.Embedding.refl (R × C)),
    ae_affineGeneralPosition ν (Equiv.prodComm C R).toEmbedding] with z hA hT
  exact fun _ hP hQ => unique_of_affine_general_position hA
    (affineGeneralPosition_neg hT) hP hQ

theorem iid_atomless_unique {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν] :
    ∀ᵐ z ∂Measure.pi (fun _ : R × C => ν),
      ∃ v : ℝ, BothUniqueAt (fun i j => z (i,j)) v := by
  filter_upwards [iid_atomless_unique_at_saddle (R := R) (C := C) ν] with z hz
  obtain ⟨v,p,q,hp,hq⟩ := exists_saddle (fun i j => z (i,j))
  exact ⟨v, hz v ⟨p,hp⟩ ⟨q,hq⟩⟩

/-- Exact finite-dimensional equivalence for arbitrary iid real payoffs. -/
theorem iid_ae_unique_iff_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 2 ≤ n) :
    (∀ᵐ z ∂Measure.pi (fun _ : Fin n × Fin n => ν),
      ∃ v : ℝ, BothUniqueAt (fun i j => z (i,j)) v) ↔ NoAtoms ν := by
  refine ⟨iid_ae_uniqueness_implies_noAtoms ν hn, ?_⟩
  intro h
  letI : NoAtoms ν := h
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact iid_atomless_unique ν

end GameUniqueness
