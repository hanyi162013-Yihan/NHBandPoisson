module

public import NHBandPoisson.AffineSegmentEndpointTimes
public import NHBandPoisson.BulkAffineSwitchPushforwardLaw

/-! When both endpoints converge and the limiting endpoints are
distinct, the actual switch fractions converge jointly in both
matrix views on every prescribed segment in a countable family. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointEndpointSwitchFractionObservation {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a b : I → ℂ) (A : BandMatrix W L) (i : I) (v : Bool) : FiniteBorelObservation ℝ :=
  bandJointAffineSwitchPushforward s z a (fun j ↦ segmentEndpointDirection (a j) (b j))
    (fun j ↦ ‖b j-a j‖) (fun j t ↦ t/‖b j-a j‖) A i v

def poissonDiagonalEndpointSwitchFractionObservation {I : Type*} (a b : I → ℂ)
    (p : State) (i : I) (v : Bool) : FiniteBorelObservation ℝ :=
  poissonDiagonalAffineSwitchPushforward a (fun j ↦ segmentEndpointDirection (a j) (b j))
    (fun j ↦ ‖b j-a j‖) (fun j t ↦ t/‖b j-a j‖) p i v

theorem measurable_bandJointEndpointSwitchFractionObservation {I : Type*} {W L : ℕ}
    (s : ℝ) (z : ℂ) (a b : I → ℂ) :
    Measurable (bandJointEndpointSwitchFractionObservation (W := W) (L := L) s z a b) :=
  measurable_bandJointAffineSwitchPushforward s z a _ _ fun _ ↦ (continuous_id.div_const _).measurable

theorem measurable_poissonDiagonalEndpointSwitchFractionObservation {I : Type*} (a b : I → ℂ) :
    Measurable (poissonDiagonalEndpointSwitchFractionObservation a b) :=
  measurable_poissonDiagonalAffineSwitchPushforward a _ _ fun _ ↦ (continuous_id.div_const _).measurable

def bandJointEndpointSwitchFractionLaw {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a b : I → ℂ) : ProbabilityMeasure (I → Bool → FiniteBorelObservation ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointEndpointSwitchFractionObservation s z a b)

def poissonDiagonalEndpointSwitchFractionLaw {I : Type*} (a b : I → ℂ) :
    ProbabilityMeasure (I → Bool → FiniteBorelObservation ℝ) :=
  observationLaw law (measurable_poissonDiagonalEndpointSwitchFractionObservation a b)

set_option maxHeartbeats 18000000 in
theorem exists_bandMovingEndpointSwitchFractionCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ bₙ : ℕ → I → ℂ) (a b : I → ℂ)
    (hABₙ : ∀ n i, aₙ n i ≠ bₙ n i) (hAB : ∀ i, a i ≠ b i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hB : ∀ i, Tendsto (fun n ↦ bₙ n i) atTop (𝓝 (b i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, Tendsto (fun n ↦ bandJointEndpointSwitchFractionObservation (s n) (z n)
        (aₙ n) (bₙ n) (p.2 n)) atTop (𝓝 (poissonDiagonalEndpointSwitchFractionObservation a b p.1.1)) := by
  exact exists_bandMovingAffineSwitchPushforwardCoupling hOrder hδ hδ' W L hW hL hN hScale z hz
    aₙ (fun n i ↦ segmentEndpointDirection (aₙ n i) (bₙ n i)) (fun n i ↦ ‖bₙ n i-aₙ n i‖)
    (fun n i ↦ norm_segmentEndpointDirection (hABₙ n i))
    (fun n i ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hABₙ n i).symm))
    a (fun i ↦ segmentEndpointDirection (a i) (b i)) (fun i ↦ ‖b i-a i‖)
    (fun i ↦ norm_segmentEndpointDirection (hAB i))
    (fun i ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hAB i).symm))
    hA (fun i ↦ tendsto_segmentEndpointDirection (hA i) (hB i) (hAB i))
    (fun i ↦ ((hB i).sub (hA i)).norm)
    (fun n i t ↦ t/‖bₙ n i-aₙ n i‖) (fun i t ↦ t/‖b i-a i‖)
    (fun _ _ ↦ (continuous_id.div_const _).measurable) (fun _ ↦ (continuous_id.div_const _).measurable)
    (by
      intro i f t hf
      exact hf.div (((hB i).sub (hA i)).norm) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hAB i).symm)))

set_option maxHeartbeats 18000000 in
theorem tendsto_bandJointMovingEndpointSwitchFractionLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ bₙ : ℕ → I → ℂ) (a b : I → ℂ)
    (hABₙ : ∀ n i, aₙ n i ≠ bₙ n i) (hAB : ∀ i, a i ≠ b i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hB : ∀ i, Tendsto (fun n ↦ bₙ n i) atTop (𝓝 (b i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointEndpointSwitchFractionLaw (W := W n) (L := L n)
      (s n) (z n) (aₙ n) (bₙ n)) atTop (𝓝 (poissonDiagonalEndpointSwitchFractionLaw a b)) := by
  exact tendsto_bandJointMovingAffineSwitchPushforwardLaw hOrder hδ hδ' W L hW hL hN hScale z hz
    aₙ (fun n i ↦ segmentEndpointDirection (aₙ n i) (bₙ n i)) (fun n i ↦ ‖bₙ n i-aₙ n i‖)
    (fun n i ↦ norm_segmentEndpointDirection (hABₙ n i))
    (fun n i ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hABₙ n i).symm))
    a (fun i ↦ segmentEndpointDirection (a i) (b i)) (fun i ↦ ‖b i-a i‖)
    (fun i ↦ norm_segmentEndpointDirection (hAB i))
    (fun i ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hAB i).symm))
    hA (fun i ↦ tendsto_segmentEndpointDirection (hA i) (hB i) (hAB i))
    (fun i ↦ ((hB i).sub (hA i)).norm)
    (fun n i t ↦ t/‖bₙ n i-aₙ n i‖) (fun i t ↦ t/‖b i-a i‖)
    (fun _ _ ↦ (continuous_id.div_const _).measurable) (fun _ ↦ (continuous_id.div_const _).measurable)
    (by
      intro i f t hf
      exact hf.div (((hB i).sub (hA i)).norm) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hAB i).symm)))

end NHBandPoisson
