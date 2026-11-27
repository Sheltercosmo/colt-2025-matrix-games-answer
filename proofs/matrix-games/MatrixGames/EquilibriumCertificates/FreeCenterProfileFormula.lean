import MatrixGames.EquilibriumCertificates.LocalProfilePolicyFormula

/-! # The free-center ordered-ring threshold is the actual local competitive value -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel LocalProfile Set
open scoped ENNReal NNReal
variable {n m : ℕ}

def profileCode (n m : ℕ) (g k : GridSpec) (radius s f : ℚ) : BlockFormula Empty :=
  .all (Cell n m) (.all Unit (.imp (.atom (.neg (compare (variableAt (.inl ())) (scalar f))))
    (centerCode g k (fun i : Cell n m => Sum.inr (Sum.inl i)) (.inl ()) radius s)))

noncomputable def profile (n m : ℕ) (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (radius s : ℚ) : ℝ≥0∞ :=
  value (n:=n) (m:=m) g.window (radius:ℝ) (g.width:ℝ) (g.radius:ℝ) (Rat.cast_pos.mpr og.radius_pos) og.noise_pos og.mesh_pos
    g.precision g.confidence g.fallback g.horizon g.reports (fun B => k.optimum ok B+ENNReal.ofReal (s:ℝ))

theorem profileCode_cuts (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (radius s f : ℚ)
    (sn : 0≤s) (fn : 0≤f) :
    (profileCode n m g k radius s f).holds Empty.elim ↔ ∀ (o : Cell n m→ℝ) (a : ℝ),(f:ℝ)<a →
      ∃ T : g.Tree n m,fitsCenter g k og ok T o a radius s := by
  let name : BoardNames n m (Unit⊕(Cell n m⊕Empty)) := fun i => .inr (.inl i)
  let u : Unit⊕(Cell n m⊕Empty) := .inl ()
  have test (o : Cell n m→ℝ) (v : Unit→ℝ) :
      (Formula.neg (compare (variableAt u) (scalar f))).holds (Sum.elim v (Sum.elim o Empty.elim)) ↔ (f:ℝ)<v () := by
    simp [Formula.holds,compare_holds,variableAt,Circuit.eval,Term.eval,u,not_le]
  have fp : 0≤(f:ℝ) := Rat.cast_nonneg.mpr fn
  constructor
  · intro h o a lt
    let v := fun _ : Unit => a
    exact (centerCode_iff g k og ok name u radius s sn (Sum.elim v (Sum.elim o Empty.elim)) (lt_of_le_of_lt fp lt)).mp
      (h o v ((test o v).mpr lt))
  · intro h o v above
    have lt := (test o v).mp above
    exact (centerCode_iff g k og ok name u radius s sn (Sum.elim v (Sum.elim o Empty.elim)) (lt_of_le_of_lt fp lt)).mpr
      (h o (v ()) lt)

theorem profileCode_iff (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (radius s f : ℚ)
    (sp : 0<s) (confidence : 0≤k.confidence) (fn : 0≤f) :
    (profileCode n m g k radius s f).holds Empty.elim ↔ profile n m g k og ok radius s≤ENNReal.ofReal (f:ℝ) := by
  rw [profileCode_cuts g k og ok radius s f sp.le fn]
  let d (B : Fin n→Fin m→ℝ) := k.optimum ok B+ENNReal.ofReal (s:ℝ)
  have dn (B) : d B≠0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (Rat.cast_pos.mpr sp)).trans_le le_add_self)
  have df (B) : d B≠⊤ := ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (by finiteness)
    (fallback_bound (k.encoder ok (fun a => B a.1 a.2)) ok.noise_pos ok.mesh_pos B _ _ (Rat.cast_nonneg.mpr confidence) _ _ _),ENNReal.ofReal_ne_top⟩
  let loc (o : Cell n m→ℝ) := localValue g.window o radius g.width g.radius (Rat.cast_pos.mpr og.radius_pos) og.noise_pos og.mesh_pos
    g.precision g.confidence g.fallback g.horizon g.reports d
  let set (o : Cell n m→ℝ) := {T : g.Tree n m // g.safe og T o}
  let price (o : Cell n m→ℝ) (T : set o) := LocalProfile.price T.val o radius g.width g.radius (Rat.cast_pos.mpr og.radius_pos)
    og.noise_pos og.mesh_pos g.precision g.fallback d
  have link (o : Cell n m→ℝ) (a : ℝ) (T : set o) : price o T≤ENNReal.ofReal a ↔ fitsCenter g k og ok T.val o a radius s := by
    constructor
    · intro h
      refine ⟨T.property,fun B nearB => (ENNReal.div_le_iff (dn B) (df B)).mp ?_⟩
      exact (le_iSup (fun X : {B : Fin n→Fin m→ℝ // near o radius B} => g.bill og T.val o X.val/d X.val) ⟨B,nearB⟩).trans h
    · rintro ⟨_,h⟩
      apply iSup_le; intro B
      exact (ENNReal.div_le_iff (dn B.val) (df B.val)).mpr (h B.val B.property)
  change _ ↔ (⨆ o,loc o)≤ENNReal.ofReal (f:ℝ)
  rw [iSup_le_iff]
  constructor
  · intro h o
    apply ENNReal.le_of_forall_pos_le_add
    intro e ep _
    have er : 0<(e:ℝ) := by exact_mod_cast ep
    obtain ⟨T,fit⟩ := h o ((f:ℝ)+e) (lt_add_of_pos_right _ er)
    let X : set o := ⟨T,fit.1⟩
    have hprice := (link o _ X).mpr fit
    rw [ENNReal.ofReal_add (Rat.cast_nonneg.mpr fn) e.coe_nonneg,ENNReal.ofReal_coe_nnreal] at hprice
    exact (iInf_le (price o) X).trans hprice
  · intro h o a lt
    have pos := (Rat.cast_nonneg.mpr fn).trans_lt lt
    have hn : (⨅ X,price o X)<ENNReal.ofReal a := (h o).trans_lt ((ENNReal.ofReal_lt_ofReal_iff pos).mpr lt)
    obtain ⟨X,fit⟩ := iInf_lt_iff.mp hn
    exact ⟨X.val,(link o a X).mp fit.le⟩

end GameUniqueness.EquilibriumCertificates.OrderedRing
