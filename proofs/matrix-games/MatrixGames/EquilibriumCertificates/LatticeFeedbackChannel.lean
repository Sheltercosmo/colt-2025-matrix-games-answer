import MatrixGames.EquilibriumCertificates.FeedbackReconstruction
import MatrixGames.EquilibriumCertificates.UniformBinReconstruction
import MatrixGames.EquilibriumCertificates.CalibratedObservationExperiment

/-! # Coupling the finite channel to its reconstructed real observations

Each retained symbol names an integer interval. An independent private
uniform displacement inside each interval gives a real table on which the
compiled algorithm runs. The laws of the finite decision inputs and the
reconstructed real table follow from the same product experiment.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function UniformSmoothing ObservationBins BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ} {A : Fin n→Fin m→ℝ} {η r h : ℝ}
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

def retained (W : Finset ℤ) (i : ℤ) : Option W := if hi : i∈W then some ⟨i,hi⟩ else none
def windowBin (W : Finset ℤ) (o h x : ℝ) := retained W (index o h x)
theorem windowBin_m (W : Finset ℤ) (o h : ℝ) : Measurable (windowBin W o h) :=
  (measurable_of_countable (retained W)).comp (index_measurable o h)

def jitterDraw (r : ℝ) (hr : 0<r) : ℝ→ℝ := by
  letI := jitter_probability hr
  exact Classical.choose (private_uniform_simulates_real (jitter r))
theorem jitterDraw_law (r : ℝ) (hr : 0<r) : MeasurePreserving (jitterDraw r hr) seedLaw (jitter r) := by
  letI := jitter_probability hr
  exact ⟨(Classical.choose_spec (private_uniform_simulates_real (jitter r))).1,
    (Classical.choose_spec (private_uniform_simulates_real (jitter r))).2⟩

def gridEncoder (W : Finset ℤ) (o : Cell n m→ℝ) (h r : ℝ) (hr : 0<r) :
    RandomizedEncoder n m (Option W) where
  symbol a z := windowBin W (o a) h (z.1+jitterDraw r hr z.2)
  measurable_symbol _ := (windowBin_m W _ _).comp (measurable_fst.add ((jitterDraw_law r hr).measurable.comp measurable_snd))

theorem gridEncoder_law (W : Finset ℤ) (o : Cell n m→ℝ) (h r : ℝ) (hr : 0<r)
    (E : CellLaws A (sqNN η)) (a : Cell n m) :
    MeasurePreserving (windowBin W (o a) h) (smoothedLaw (E.marginal a) id r)
      (symbolLaw (gridEncoder W o h r hr) E a) := by
  letI := E.probability a
  letI := jitter_probability hr
  have noise := (MeasurePreserving.id (E.marginal a)).prod (jitterDraw_law r hr)
  have shift : MeasurePreserving (fun z : ℝ×ℝ => z.1+z.2) ((E.marginal a).prod (jitter r))
      (smoothedLaw (E.marginal a) id r) := ⟨measurable_fst.add measurable_snd,rfl⟩
  exact ⟨windowBin_m ..,by
    rw [←(shift.comp noise).map_eq,Measure.map_map (windowBin_m ..) (shift.comp noise).measurable]
    rfl⟩

abbrev WithinSeed (n m H : ℕ) := (Slots n m H→ℝ) × ℝ
def withinLaw (n m H : ℕ) (h : ℝ) := (Measure.pi (fun _ : Slots n m H => jitter (h/2))).prod seedLaw

def gridReconstruction (W : Finset ℤ) (o : Cell n m→ℝ) (h : ℝ) (H : ℕ) :
    Reconstruction n m W (WithinSeed n m H) where
  seed := Prod.snd
  seed_m := measurable_snd
  read t w := edge (o w.2.1) h w.2.2.val+h/2+(if ht : t<H then w.1.1 (⟨t,ht⟩,w.2.1) else 0)
  read_m t := by
    apply Measurable.add
    · exact (measurable_of_countable (fun p : Cell n m × W => edge (o p.1) h p.2.val+h/2)).comp measurable_snd
    · by_cases ht : t<H
      · simp only [dif_pos ht]
        exact measurable_from_prod_countable (fun p : Cell n m × W => (measurable_pi_apply ((⟨t,ht⟩,p.1) : Slots n m H)).comp measurable_fst)
      · simp [ht,measurable_const]

abbrev JointInput (n m H : ℕ) := (Slots n m H→ℝ) × WithinSeed n m H
def jointLaw (E : CellLaws A (sqNN η)) (r h : ℝ) (H : ℕ) : Measure (JointInput n m H) :=
  (Measure.pi fun t : Slots n m H => smoothedLaw (E.marginal t.2) id r).prod (withinLaw n m H h)

def finiteInputs (W : Finset ℤ) (o : Cell n m→ℝ) (h : ℝ) (w : JointInput n m H) :=
  ((fun t : Slots n m H => windowBin W (o t.2) h (w.1 t)),w.2)
def realInputs (o : Cell n m→ℝ) (h : ℝ) (w : JointInput n m H) :=
  ((fun t : Slots n m H => midpoint (o t.2) h (w.1 t) + w.2.1 t),w.2.2)

theorem finiteInputs_law (W : Finset ℤ) (o : Cell n m→ℝ) (H : ℕ) (hp : 0<h)
    (hr : 0<r) (E : CellLaws A (sqNN η)) :
    MeasurePreserving (finiteInputs (H:=H) W o h) (jointLaw E r h H)
      ((Measure.pi fun t : Slots n m H => symbolLaw (gridEncoder W o h r hr) E t.2).prod (withinLaw n m H h)) := by
  letI := jitter_probability (half_pos hp)
  letI (i : Slots n m H) := E.probability i.2
  letI (i : Slots n m H) := smoothed_probability (μ:=E.marginal i.2) measurable_id hr
  letI : IsProbabilityMeasure (withinLaw n m H h) := inferInstanceAs (IsProbabilityMeasure ((Measure.pi fun _ : Slots n m H => jitter (h/2)).prod seedLaw))
  exact (measurePreserving_pi _ _ (fun t : Slots n m H => gridEncoder_law W o h r hr E t.2)).prod (MeasurePreserving.id _)

private theorem zip_seed {ι : Type*} [Fintype ι] (S J R : ι→Measure ℝ)
    [∀ i,IsProbabilityMeasure (S i)] [∀ i,IsProbabilityMeasure (J i)] [∀ i,IsProbabilityMeasure (R i)]
    (f : ι→ℝ×ℝ→ℝ) (mp : ∀ i,MeasurePreserving (f i) ((S i).prod (J i)) (R i)) :
    MeasurePreserving (fun w : (ι→ℝ) × ((ι→ℝ)×ℝ) => ((fun i => f i (w.1 i,w.2.1 i)),w.2.2))
      ((Measure.pi S).prod ((Measure.pi J).prod seedLaw)) ((Measure.pi R).prod seedLaw) := by
  have assoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc (Measure.pi S) (Measure.pi J) seedLaw)
  have zip := MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι S J)
  exact (((measurePreserving_pi _ _ mp).comp zip).prod (MeasurePreserving.id seedLaw)).comp assoc

theorem realInputs_law (o : Cell n m→ℝ) (H : ℕ) (hp : 0<h) (hr : 0<r) (E : CellLaws A (sqNN η)) :
    MeasurePreserving (realInputs (H:=H) o h) (jointLaw E r h H)
      ((Measure.pi fun t : Slots n m H => reconstructedLaw (E.marginal t.2) id (o t.2) h r).prod seedLaw) := by
  let S (t : Slots n m H) := smoothedLaw (E.marginal t.2) id r
  letI (t : Slots n m H) : IsProbabilityMeasure (S t) := by letI := E.probability t.2; exact smoothed_probability measurable_id hr
  letI := jitter_probability (half_pos hp)
  letI (t : Slots n m H) : IsProbabilityMeasure (reconstructedLaw (E.marginal t.2) id (o t.2) h r) := by
    letI := E.probability t.2
    letI := smoothed_probability (μ:=E.marginal t.2) measurable_id hr
    exact smoothed_probability (midpoint_measurable _ _) (half_pos hp)
  have rec (t : Slots n m H) : MeasurePreserving (fun z : ℝ×ℝ => midpoint (o t.2) h z.1+z.2)
      ((S t).prod (jitter (h/2))) (reconstructedLaw (E.marginal t.2) id (o t.2) h r) :=
    ⟨((midpoint_measurable _ _).comp measurable_fst).add measurable_snd,rfl⟩
  exact zip_seed S (fun _ => jitter (h/2)) _ _ rec

theorem retained_read (W : Finset ℤ) (o : Cell n m→ℝ) (h : ℝ) (w : JointInput n m H)
    (t : Fin H) (a : Cell n m) (y : W) (keep : (finiteInputs W o h w).1 (t,a)=some y) :
    (gridReconstruction W o h H).read t (w.2,a,y)=(realInputs o h w).1 (t,a) := by
  change retained W (index (o a) h (w.1 (t,a)))=some y at keep
  unfold retained at keep
  split at keep
  · cases Option.some.inj keep; simp [gridReconstruction,realInputs,ObservationBins.midpoint,t.isLt]
  · contradiction

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
