module

public import NHBandPoisson.BulkAffineSwitchWaitCoupling
public import NHBandPoisson.WeakObservationLawStability

/-! Joint weak convergence holds for whole-line switch waits and
the length and fractional position of the containing cell. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointAffineSwitchReadoutLaw {I Y : Type*} [MeasurableSpace Y] {W L : ℕ}
    (s : ℝ) (z : ℂ) (a u : I → ℂ) (f : (ℝ≥0∞ × ℝ≥0∞) → Y) (hf : Measurable f) :
    ProbabilityMeasure (I → Bool → Y) :=
  observationLaw (matrixLaw W L) (show Measurable (fun A i v ↦ f
    (bandJointAffineSwitchWaitPair s z a u A i v)) from
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun v ↦ hf.comp
        (((measurable_pi_apply v).comp (measurable_pi_apply i)).comp
          (measurable_bandJointAffineSwitchWaitPair s z a u)))

def poissonDiagonalAffineSwitchReadoutLaw {I Y : Type*} [MeasurableSpace Y]
    (a u : I → ℂ) (f : (ℝ≥0∞ × ℝ≥0∞) → Y) (hf : Measurable f) :
    ProbabilityMeasure (I → Bool → Y) :=
  observationLaw law (show Measurable (fun p i v ↦ f (poissonDiagonalAffineSwitchWaitPair a u p i v)) from
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦ hf.comp (measurable_affineSwitchWaitPair (a i) (u i)))

set_option maxHeartbeats 6500000 in
theorem tendsto_bandJointMovingAffineSwitchReadoutLaw
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ uₙ : ℕ → I → ℂ) (huₙ : ∀ n i, ‖uₙ n i‖ = 1)
    (a u : I → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i)))
    (f : (ℝ≥0∞ × ℝ≥0∞) → Y) (hf : Measurable f)
    (hCont : ∀ i, ∀ᵐ p ∂law, ContinuousAt f (affineSwitchWaitPair (a i) (u i) p)) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointAffineSwitchReadoutLaw (W := W n) (L := L n) (s n) (z n) (aₙ n) (uₙ n) f hf)
      atTop (𝓝 (poissonDiagonalAffineSwitchReadoutLaw a u f hf)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := exists_bandMovingAffineSwitchWaitCoupling
    hOrder hδ hδ' W L hW hL hN hScale z hz aₙ uₙ huₙ a u hu hA hU
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp
    (hτ.map_eq.symm ▸ inferInstance)
  let X n (A : BandMatrix (W n) (L n)) i v := f
    (bandJointAffineSwitchWaitPair (s n) (z n) (aₙ n) (uₙ n) A i v)
  let Z (p : State) i v := f (poissonDiagonalAffineSwitchWaitPair a u p i v)
  have hX n : Measurable (X n) := measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    hf.comp ((measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp (measurable_bandJointAffineSwitchWaitPair _ _ _ _)))
  have hZ : Measurable Z := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦
    hf.comp (measurable_affineSwitchWaitPair (a i) (u i))
  have hReadout : ∀ᵐ p ∂P, Tendsto (fun n ↦ X n (π n p)) atTop (𝓝 (Z (τ p))) := by
    filter_upwards [hAS,ae_all_iff.mpr fun i ↦ hτ.quasiMeasurePreserving.ae (hCont i)] with p hp hC
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro v
    exact (hC i).tendsto.comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp i) v)
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hX n).comp (hπ n))
    (hZ.comp hτ.measurable) hReadout
  have hTo : observationLaw P (hZ.comp hτ.measurable) = poissonDiagonalAffineSwitchReadoutLaw a u f hf := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (Z ∘ τ) = law.map Z
    rw [← Measure.map_map hZ hτ.measurable,hτ.map_eq]
  rw [hTo] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (X n ∘ π n) = (matrixLaw (W n) (L n)).map (X n)
  rw [← Measure.map_map (hX n) (hπ n),hSource]

theorem tendsto_bandJointMovingAffineSwitchCellLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ uₙ : ℕ → I → ℂ) (huₙ : ∀ n i, ‖uₙ n i‖ = 1)
    (a u : I → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointAffineSwitchReadoutLaw (W := W n) (L := L n) (s n) (z n)
      (aₙ n) (uₙ n) observationCellLengthFraction measurable_observationCellLengthFraction)
      atTop (𝓝 (poissonDiagonalAffineSwitchReadoutLaw a u
        observationCellLengthFraction measurable_observationCellLengthFraction)) :=
  tendsto_bandJointMovingAffineSwitchReadoutLaw hOrder hδ hδ' W L hW hL hN hScale z hz
    aₙ uₙ huₙ a u hu hA hU observationCellLengthFraction measurable_observationCellLengthFraction
    (fun i ↦ (ae_affineSwitchWaitPair_mem_positiveFinite (a i) (u i) (hu i)).mono fun _ ↦
      continuousAt_observationCellLengthFraction)

theorem map_poissonDiagonalAffineSwitchCellLaw_eval {I : Type*} (a u : I → ℂ) (i : I)
    (hu : ‖u i‖ = 1) (v : Bool) :
    (poissonDiagonalAffineSwitchReadoutLaw a u observationCellLengthFraction
      measurable_observationCellLengthFraction : Measure (I → Bool → ℝ≥0∞ × ℝ)).map (fun p ↦ p i v) =
        poissonObservationCellLengthLaw.prod openUnitUniform := by
  have hF : Measurable (fun p i v ↦ observationCellLengthFraction
      (poissonDiagonalAffineSwitchWaitPair a u p i v)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_observationCellLengthFraction.comp (measurable_affineSwitchWaitPair (a j) (u j))
  have hEval : Measurable (fun p : I → Bool → ℝ≥0∞ × ℝ ↦ p i v) :=
    (measurable_pi_apply v).comp (measurable_pi_apply i)
  change (law.map _).map _ = _
  rw [Measure.map_map hEval hF]
  exact map_law_affineSwitchCellLengthFraction (a i) (u i) hu

end NHBandPoisson
