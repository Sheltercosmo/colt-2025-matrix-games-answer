import MatrixGames.EquilibriumCertificates.IndependentEpisodes

/-! # Randomized finite observations on the original adaptive oracle

The single private uniform seed supplies a hidden parameter and independent
channel randomness. Encoding each potential raw observation therefore gives
the product of the advertised cell channels, independent of the hidden
parameter. The encoder may reserve one symbol for overflow. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m H : ℕ} {A : Fin n→Fin m→ℝ} {c : ℝ≥0}
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

abbrev Slots (n m H : ℕ) := Fin H × Cell n m

def addresses : Option (Slots n m H) → Index n m
  | none => none
  | some (t,a) => some (t.val,a)

private theorem addresses_injective : Injective (addresses (n:=n) (m:=m) (H:=H)) := by
  rintro (_|⟨s,a⟩) (_|⟨t,b⟩) eq
  · rfl
  · contradiction
  · contradiction
  · have g := Option.some.inj eq
    exact congrArg some (Prod.ext (Fin.ext (congrArg Prod.fst g)) (congrArg (fun z : ℕ×Cell n m => z.2) g))

def rawPrefix (H : ℕ) (w : Tape n m) : (Slots n m H→ℝ) × ℝ :=
  (fun t => w (some (t.1.val,t.2)),w none)

theorem rawPrefix_law (E : CellLaws A c) (H : ℕ) :
    MeasurePreserving (rawPrefix (n:=n) (m:=m) H) (law E)
      ((Measure.pi fun t : Slots n m H => E.marginal t.2).prod seedLaw) := by
  let T := Slots n m H
  let marg (j : Option T) := distribution E (addresses j)
  let idx := addresses (n:=n) (m:=m) (H:=H)
  letI (u : Option T) : IsProbabilityMeasure (marg u) := inferInstanceAs (IsProbabilityMeasure (distribution E _))
  have pref : MeasurePreserving (fun w : Tape n m => fun u : Option T => w (idx u)) (law E) (Measure.pi marg) := by
    refine ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),?_⟩
    have ind := (independent_coordinates E).precomp (addresses_injective (n:=n) (m:=m) (H:=H))
    have joint := (iIndepFun_iff_map_fun_eq_pi_map (fun j =>
      (show Measurable (fun w : Tape n m => w (idx j)) from measurable_pi_apply _).aemeasurable)).mp ind
    exact joint.trans (congrArg Measure.pi (funext fun u => marginal_map E _))
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option T => ℝ)
  have unpack : MeasurePreserving e.symm ((Measure.pi fun i => marg (some i)).prod (marg none)) (Measure.pi marg) :=
    ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd marg⟩
  exact (MeasurePreserving.symm e.symm unpack).comp pref

variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Y]

structure RandomizedEncoder (n m : ℕ) (Y : Type*) [MeasurableSpace Y] where
  symbol : Cell n m → ℝ × ℝ → Y
  measurable_symbol : ∀ a, Measurable (symbol a)

def symbolLaw (D : RandomizedEncoder n m Y) (E : CellLaws A c) (a : Cell n m) : Measure Y :=
  ((E.marginal a).prod seedLaw).map (D.symbol a)

instance (D : RandomizedEncoder n m Y) (E : CellLaws A c) (a : Cell n m) :
    IsProbabilityMeasure (symbolLaw D E a) := by
  letI := E.probability a
  exact isProbabilityMeasure_map (D.measurable_symbol a).aemeasurable

/-- The decoder and private strategy parameter are chosen independently of
the payoff matrix and the observations' marginal laws. -/
theorem encoder_on_original_tape (D : RandomizedEncoder n m Y) (H : ℕ) (ν : Measure Ω)
    [IsProbabilityMeasure ν] :
    ∃ decode : ℝ→(Slots n m H→ℝ)×Ω, Measurable decode ∧
      ∀ (A : Fin n→Fin m→ℝ) (c : ℝ≥0) (E : CellLaws A c),
        MeasurePreserving
          (fun ω : Tape n m =>
            ((fun t : Slots n m H => D.symbol t.2 (ω (some (t.1.val,t.2)),(decode (ω none)).1 t)),
              (decode (ω none)).2))
          (law E) ((Measure.pi fun t : Slots n m H => symbolLaw D E t.2).prod ν) := by
  let T := Slots n m H
  let η := Measure.pi (fun _ : T => seedLaw)
  obtain ⟨decode,dm,dp⟩ := private_uniform_simulates (η.prod ν)
  refine ⟨decode,dm,?_⟩
  intro A c E
  let μ := Measure.pi (fun t : T => E.marginal t.2)
  letI (t : T) : IsProbabilityMeasure (E.marginal t.2) := E.probability t.2
  have de : MeasurePreserving decode seedLaw (η.prod ν) := ⟨dm,dp⟩
  have first := ((MeasurePreserving.id μ).prod de).comp (rawPrefix_law E H)
  have middle := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ η ν)).comp first
  have zip := MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow ℝ ℝ T (fun t => E.marginal t.2)
    (fun _ => seedLaw))
  have code := measurePreserving_pi (fun t : T => (E.marginal t.2).prod seedLaw)
    (fun t : T => symbolLaw D E t.2) (fun t : T => (show MeasurePreserving (D.symbol t.2)
      ((E.marginal t.2).prod seedLaw) (symbolLaw D E t.2) from ⟨D.measurable_symbol _,rfl⟩))
  exact ((code.comp zip).prod (MeasurePreserving.id ν)).comp middle

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
