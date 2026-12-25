module

public import NHBandPoisson.BulkAffineSwitchPointProcess
public import NHBandPoisson.ObservationLawFromCoupling

/-! Converging coordinate maps can be applied to the matched switch
times before taking their joint weak law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

def bandJointAffineSwitchPushforward {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) (g : I → ℝ → Y) (A : BandMatrix W L)
    (i : I) (v : Bool) : FiniteBorelObservation Y :=
  FiniteBorelObservation.pushforward (g i) (bandJointAffineSwitchObservation s z a u r A i v)

def poissonDiagonalAffineSwitchPushforward {I : Type*} (a u : I → ℂ)
    (r : I → ℝ) (g : I → ℝ → Y) (p : State) (i : I) (v : Bool) : FiniteBorelObservation Y :=
  FiniteBorelObservation.pushforward (g i) (poissonDiagonalAffineSwitchObservation a u r p i v)

theorem measurable_bandJointAffineSwitchPushforward {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) {g : I → ℝ → Y} (hg : ∀ i, Measurable (g i)) :
    Measurable (bandJointAffineSwitchPushforward (W := W) (L := L) s z a u r g) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro v
  exact (FiniteBorelObservation.measurable_pushforward (hg i)).comp
    ((measurable_bandAffineSegmentSwitchObservation s z (a i) (u i) (r i)).comp
      (measurable_cutPairView W L v))

theorem measurable_poissonDiagonalAffineSwitchPushforward {I : Type*} (a u : I → ℂ)
    (r : I → ℝ) {g : I → ℝ → Y} (hg : ∀ i, Measurable (g i)) :
    Measurable (poissonDiagonalAffineSwitchPushforward a u r g) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦
    (FiniteBorelObservation.measurable_pushforward (hg i)).comp
      (measurable_poissonAffineSegmentSwitchObservation (a i) (u i) (r i))

def bandJointAffineSwitchPushforwardLaw {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) {g : I → ℝ → Y} (hg : ∀ i, Measurable (g i)) :
    ProbabilityMeasure (I → Bool → FiniteBorelObservation Y) :=
  observationLaw (matrixLaw W L) (measurable_bandJointAffineSwitchPushforward s z a u r hg)

def poissonDiagonalAffineSwitchPushforwardLaw {I : Type*} (a u : I → ℂ)
    (r : I → ℝ) {g : I → ℝ → Y} (hg : ∀ i, Measurable (g i)) :
    ProbabilityMeasure (I → Bool → FiniteBorelObservation Y) :=
  observationLaw law (measurable_poissonDiagonalAffineSwitchPushforward a u r hg)

set_option maxHeartbeats 18000000 in
theorem tendsto_bandJointMovingAffineSwitchPushforwardLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ uₙ : ℕ → I → ℂ) (rₙ : ℕ → I → ℝ)
    (huₙ : ∀ n i, ‖uₙ n i‖ = 1) (hrₙ : ∀ n i, 0 < rₙ n i)
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i)))
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i)))
    (gₙ : ℕ → I → ℝ → Y) (g : I → ℝ → Y)
    (hgₙ : ∀ n i, Measurable (gₙ n i)) (hg : ∀ i, Measurable (g i))
    (hG : ∀ i {f : ℕ → ℝ} {t : ℝ}, Tendsto f atTop (𝓝 t) →
      Tendsto (fun n ↦ gₙ n i (f n)) atTop (𝓝 (g i t))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointAffineSwitchPushforwardLaw (W := W n) (L := L n) (s n) (z n)
      (aₙ n) (uₙ n) (rₙ n) (hgₙ n)) atTop (𝓝 (poissonDiagonalAffineSwitchPushforwardLaw a u r hg)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := exists_bandMovingAffineSwitchPushforwardCoupling hOrder
    hδ hδ' W L hW hL hN hScale z hz aₙ uₙ rₙ huₙ hrₙ a u r hu hr hA hU hR gₙ g hgₙ hg hG
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1
  have hπ n : MeasurePreserving (π n) P (matrixLaw (W n) (L n)) :=
    ⟨(measurable_pi_apply n).comp measurable_snd,hSource n⟩
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  exact tendsto_observationLaw_of_measurePreserving_coupling P _ _ hπ hτ
    (fun n ↦ measurable_bandJointAffineSwitchPushforward (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (hgₙ n))
    (measurable_poissonDiagonalAffineSwitchPushforward a u r hg) hAS

end NHBandPoisson
