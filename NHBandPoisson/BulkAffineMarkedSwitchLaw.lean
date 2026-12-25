module

public import NHBandPoisson.BulkAffineGeometricSwitchTimes
public import NHBandPoisson.DirectedSegmentSwitchObservation
public import NHBandPoisson.ObservationLawFromCoupling

/-! Recording both adjacent winning eigenvalues at every switch
preserves joint convergence on countably many moving affine segments. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

set_option synthInstance.maxSize 1024

def bandJointAffineMarkedSwitchObservation {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) (A : BandMatrix W L) (i : I) (v : Bool) :
    FiniteBorelObservation SegmentSwitchMark :=
  let x := bandSegmentUnfoldedPoints s z (cutPairView A v)
  directedSegmentSwitchObservation (fun j ↦ (u i)⁻¹*(x j-a i)) x (r i)

def poissonDiagonalAffineMarkedSwitchObservation {I : Type*} (a u : I → ℂ)
    (r : I → ℝ) (p : State) (i : I) (_ : Bool) : FiniteBorelObservation SegmentSwitchMark :=
  directedSegmentSwitchObservation (fun j ↦ (u i)⁻¹*(radialSpectralPoint p j-a i)) (radialSpectralPoint p) (r i)

theorem measurable_bandJointAffineMarkedSwitchObservation {I : Type*} {W L : ℕ}
    (s : ℝ) (z : ℂ) (a u : I → ℂ) (r : I → ℝ) :
    Measurable (bandJointAffineMarkedSwitchObservation (W := W) (L := L) s z a u r) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro v
  have hX (j : Fin (Fintype.card (Site W L))) : Measurable
      (fun A : BandMatrix W L ↦ bandSegmentUnfoldedPoints s z (cutPairView A v) j) :=
    ((measurable_pi_apply j).comp (measurable_unfoldedRingEigenvalues s z)).comp
      (measurable_cutPairView W L v)
  exact measurable_directedSegmentSwitchObservation
    (fun j ↦ ((hX j).sub_const (a i)).const_mul (u i)⁻¹) hX (r i)

theorem measurable_poissonDiagonalAffineMarkedSwitchObservation {I : Type*} (a u : I → ℂ) (r : I → ℝ) :
    Measurable (poissonDiagonalAffineMarkedSwitchObservation a u r) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_directedSegmentSwitchObservation
      (fun j ↦ ((measurable_radialSpectralPoint j).sub_const (a i)).const_mul (u i)⁻¹)
      measurable_radialSpectralPoint (r i)

set_option maxHeartbeats 20000000 in
theorem exists_bandMovingAffineMarkedSwitchCoupling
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
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P,
        Tendsto (fun n ↦ bandJointAffineMarkedSwitchObservation (s n) (z n) (aₙ n) (uₙ n) (rₙ n) (p.2 n))
          atTop (𝓝 (poissonDiagonalAffineMarkedSwitchObservation a u r p.1.1)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  have hMatched := ae_all_iff.mpr fun i : I ↦ ae_bandMovingAffineMarkedSwitches_on_orderedCoupling W L s z hN
    P hTarget hAS (fun n ↦ aₙ n i) (fun n ↦ uₙ n i) (fun n ↦ rₙ n i)
    (fun n ↦ huₙ n i) (fun n ↦ hrₙ n i) (a i) (u i) (hu i) (hr i) (hA i) (hU i) (hR i)
  refine ⟨P,hTarget,hSource,?_⟩
  filter_upwards [hMatched] with p hp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro v
  obtain ⟨E,hE,T,F,_,hT,hInj,hNear,hEventually⟩ := hp i
  let : Fintype E := hE.fintype
  let x := radialSpectralPoint p.1.1
  have hLimit : poissonDiagonalAffineMarkedSwitchObservation a u r p.1.1 i v =
      FiniteBorelObservation.ofAtoms Finset.univ T :=
    directedSegmentSwitchObservation_eq_ofAtoms (fun j ↦ (u i)⁻¹*(x j-a i)) x (r i) hInj.of_comp hT
  rw [hLimit]
  have hConv := (FiniteBorelObservation.continuous_ofAtoms (X := SegmentSwitchMark)
    (Finset.univ : Finset E)).continuousAt.tendsto.comp (hNear v)
  refine hConv.congr' ?_
  filter_upwards [hEventually] with n hn
  let y := bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)
  exact (directedSegmentSwitchObservation_eq_ofAtoms (fun j ↦ (uₙ n i)⁻¹*(y j-aₙ n i)) y
    (rₙ n i) (hn v).1.of_comp (hn v).2.2).symm

def bandJointAffineMarkedSwitchLaw {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (r : I → ℝ) : ProbabilityMeasure (I → Bool → FiniteBorelObservation SegmentSwitchMark) :=
  observationLaw (matrixLaw W L) (measurable_bandJointAffineMarkedSwitchObservation s z a u r)

def poissonDiagonalAffineMarkedSwitchLaw {I : Type*} (a u : I → ℂ) (r : I → ℝ) :
    ProbabilityMeasure (I → Bool → FiniteBorelObservation SegmentSwitchMark) :=
  observationLaw law (measurable_poissonDiagonalAffineMarkedSwitchObservation a u r)

set_option maxHeartbeats 18000000 in
theorem tendsto_bandJointMovingAffineMarkedSwitchLaw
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
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointAffineMarkedSwitchLaw (W := W n) (L := L n) (s n) (z n) (aₙ n) (uₙ n) (rₙ n))
      atTop (𝓝 (poissonDiagonalAffineMarkedSwitchLaw a u r)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := exists_bandMovingAffineMarkedSwitchCoupling hOrder
    hδ hδ' W L hW hL hN hScale z hz aₙ uₙ rₙ huₙ hrₙ a u r hu hr hA hU hR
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
    (fun n ↦ measurable_bandJointAffineMarkedSwitchObservation (s n) (z n) (aₙ n) (uₙ n) (rₙ n))
    (measurable_poissonDiagonalAffineMarkedSwitchObservation a u r) hAS

end NHBandPoisson
