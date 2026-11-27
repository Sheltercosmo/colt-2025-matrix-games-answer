import MatrixGames.EquilibriumCertificates.AdaptiveExperiment
import MatrixGames.EquilibriumCertificates.SequentialContrast

/-! A repeated deterministic sampling block for an arbitrary signed linear
contrast. Its concentration is derived from the actual independent cell laws. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace GameUniqueness.EquilibriumCertificates.BlockContrast

open AdaptiveExperiment SequentialContrast
variable {n m M : ℕ} {B : Fin n → Fin m → ℝ} {c : ℝ≥0}

/-- Signed weights are on observations, so repeated occurrences of one cell
allow different numbers of samples to be allocated to different entries. -/
structure Design (n m M : ℕ) where
  cell : Fin M → Cell n m
  weight : Fin M → ℝ
  offset : ℕ := 0

def target (P : Design n m M) (B : Fin n → Fin m → ℝ) :=
  ∑ u, P.weight u * B (P.cell u).1 (P.cell u).2

def sqNN (a : ℝ) : ℝ≥0 := ⟨a^2,sq_nonneg _⟩
noncomputable def proxy (P : Design n m M) (c : ℝ≥0) := ∑ u, sqNN (P.weight u)*c

def addr (P : Design n m M) (b : ℕ) (u : Fin M) : Index n m :=
  some (P.offset + (u.val+b*M),P.cell u)

noncomputable def read (P : Design n m M) (b : ℕ) (ω : Tape n m) :=
  ∑ u, P.weight u * ω (addr P b u)

theorem scale_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (h : HasSubgaussianMGF X v μ) (a : ℝ) :
    HasSubgaussianMGF (fun ω => a*X ω) (sqNN a*v) μ where
  integrable_exp_mul t := by simpa only [mul_assoc] using h.integrable_exp_mul (t*a)
  mgf_le t := by
    have hh := h.mgf_le (t*a)
    unfold mgf at hh ⊢
    simp only [mul_assoc] at hh
    refine hh.trans_eq ?_
    congr 1
    change (v:ℝ)*(t*a)^2/2 = (a^2*v)*t^2/2
    ring

private theorem centered {k : ℕ} (P : Design n m M) (E : CellLaws B c) :
    HasSubgaussianMGF
      (fun ω => ∑ z : Fin k × Fin M,
        P.weight z.2 * (ω (addr P z.1 z.2) - B (P.cell z.2).1 (P.cell z.2).2))
      (k * proxy P c) (law E) := by
  let ix := fun z : Fin k × Fin M => addr P z.1 z.2
  have inj : ix.Injective := by
    rintro ⟨b,u⟩ ⟨d,v⟩ he
    have eq : u.val+b.val*M=v.val+d.val*M := Nat.add_left_cancel (congrArg Prod.fst (Option.some.inj he))
    have hM := Nat.zero_lt_of_lt u.isLt
    have hb : b=d := by
      apply Fin.ext
      simpa [Nat.add_mul_div_right _ _ hM,Nat.div_eq_of_lt u.isLt,Nat.div_eq_of_lt v.isLt] using
        congrArg (fun x => x/M) eq
    subst d
    exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel eq))
  let g (z : Fin k × Fin M) (x : ℝ) := P.weight z.2 * (x-B (P.cell z.2).1 (P.cell z.2).2)
  have ind := ((independent_coordinates E).precomp inj).comp g (fun z => by dsimp [g]; fun_prop)
  have hg (z : Fin k × Fin M) : HasSubgaussianMGF (fun ω : Tape n m => g z (ω (ix z)))
      (sqNN (P.weight z.2)*c) (law E) := by
    have hm : HasSubgaussianMGF (g z) (sqNN (P.weight z.2)*c)
        ((law E).map (fun ω : Tape n m => ω (ix z))) := by
      rw [marginal_map]
      exact scale_mgf (E.proxy (P.cell z.2)) (P.weight z.2)
    exact HasSubgaussianMGF.of_map (μ:=law E) (Y:=fun ω : Tape n m => ω (ix z))
      (X:=g z) (measurable_pi_apply _).aemeasurable hm
  have all := HasSubgaussianMGF.sum_of_iIndepFun ind (s:=Finset.univ)
    (c:=fun z : Fin k × Fin M => sqNN (P.weight z.2)*c) (fun z _ => hg z)
  have total : (∑ z : Fin k × Fin M, sqNN (P.weight z.2)*c) = k*proxy P c := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : Fin k, proxy P c) = _
    simp
  rw [total] at all
  exact all

private theorem centered_eq (P : Design n m M) (B : Fin n → Fin m → ℝ) (t : ℕ) (ω : Tape n m) :
    (∑ z : Fin (t+1) × Fin M,
        P.weight z.2 * (ω (addr P z.1 z.2) - B (P.cell z.2).1 (P.cell z.2).2))
      = (t+1:ℕ) * (average (read P) t ω - target P B) := by
  simp only [SequentialContrast.average, read, target, Fintype.sum_prod_type,
    mul_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem weighted_tail_at (P : Design n m M) (E : CellLaws B c) {d : ℝ} (hd : 0<d)
    {v : ℝ≥0} (hbound : proxy P c ≤ v) (hv : 0<v) (t : ℕ) :
    law E {ω | d/3 < |average (read P) t ω-target P B|} ≤
      ENNReal.ofReal (2*(ratio d v)^(t+1)) := by
  let k := t+1
  let τ : ℝ := (k:ℝ)*(d/3)
  let X (ω : Tape n m) := (k:ℝ) * (average (read P) t ω - target P B)
  have hh0 : HasSubgaussianMGF X (k*proxy P c) (law E) :=
    (centered (k:=k) P E).congr (Filter.Eventually.of_forall (centered_eq P B t))
  have hh : HasSubgaussianMGF X (k*v) (law E) := by
    refine ⟨hh0.integrable_exp_mul,fun t => (hh0.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    push_cast
    gcongr
  have hτ : 0≤τ := by dsimp [τ]; positivity
  have Hpos := hh.measure_ge_le hτ
  have Hneg := (scale_mgf hh (-1)).measure_ge_le hτ
  simp only [sqNN, neg_sq,one_pow,NNReal.coe_mk,NNReal.coe_mul,NNReal.coe_natCast,
    one_mul,neg_one_mul] at Hneg
  have hkt : 0<(k:ℝ) := by dsimp [k]; positivity
  have sub : {ω | d/3 < |average (read P) t ω-target P B|} ⊆
      {ω | τ ≤ X ω} ∪ {ω | τ ≤ -X ω} := by
    intro ω h
    change d/3 < |SequentialContrast.average (read P) t ω - target P B| at h
    rcases lt_abs.mp h with h'|h'
    · exact Or.inl (mul_le_mul_of_nonneg_left h'.le hkt.le)
    · right
      change (k:ℝ)*(d/3) ≤ -((k:ℝ)*_)
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hkt.le
  have A := (measureReal_mono (μ:=law E) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add Hpos Hneg))
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have alg : -τ^2 / (2*((k*v:ℝ≥0):ℝ)) = (k:ℝ)*(-(d/3)^2/(2*v)) := by
    dsimp [τ]
    push_cast
    field_simp
    ring
  have alg' : -τ^2 / (2*((k:ℝ)*v)) = (k:ℝ)*(-(d/3)^2/(2*v)) := by simpa using alg
  rw [alg,alg',Real.exp_nat_mul] at A
  simpa only [ratio,k,← two_mul,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal A

theorem weighted_tail (P : Design n m M) (E : CellLaws B c) {d : ℝ} (hd : 0<d)
    (hv : 0<proxy P c) (t : ℕ) :
    law E {ω | d/3 < |average (read P) t ω-target P B|} ≤
      ENNReal.ofReal (2*(ratio d (proxy P c))^(t+1)) :=
  weighted_tail_at P E hd le_rfl hv t

theorem named_expected (P : Design n m M) (E : CellLaws B c) {d : ℝ} (hd : 0<d)
    (hv : 0<proxy P c) (hr : ratio d (proxy P c)<1) :
    (∫⁻ ω, blocks (read P) (target P B) d ω ∂law E) ≤
      1+ENNReal.ofReal (2*ratio d (proxy P c)/(1-ratio d (proxy P c))) :=
  named_expected_of_tails _ (fun t => by unfold read; fun_prop) hr (weighted_tail P E hd hv)

theorem false_acceptance (P : Design n m M) (E : CellLaws B c) {a d : ℝ} (hd : 0<d)
    (hfalse : d ≤ |target P B-a|) (hv : 0<proxy P c) (hr : ratio d (proxy P c)<1) :
    law E (ever (read P) a d) ≤ ENNReal.ofReal (2*ratio d (proxy P c)/(1-ratio d (proxy P c))) :=
  false_acceptance_of_tails _ hd hfalse hr (weighted_tail P E hd hv)

end GameUniqueness.EquilibriumCertificates.BlockContrast
