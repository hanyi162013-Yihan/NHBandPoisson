module

public import NHBandPoisson.PeriodicOrderedAnchorDirectionLaw

/-! Independent spherical and exponential direction limits at every radial
rank, jointly with the entire Poisson sampled-anchor profile process. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def sphericalSingleAnchorDirectionLaw (W : ℕ) : ProbabilityMeasure (Fin W → ℝ) :=
  ⟨sphericalCoordinateShareLaw W, inferInstance⟩

def independentUnitExpAnchorDirectionLaw (d : ℕ) : ProbabilityMeasure (Fin d → ℝ) :=
  ⟨unitExpSample d, inferInstance⟩

def scaledLeadingAnchorShares (W d : ℕ) (x : Fin W → ℝ) : Fin d → ℝ :=
  scaledLeadingCoordinateShares W 1 d (fun _ ↦ x) 0

theorem measurable_scaledLeadingAnchorShares (W d : ℕ) : Measurable (scaledLeadingAnchorShares W d) :=
  (measurable_pi_apply (0 : Fin 1)).comp
    ((measurable_scaledLeadingCoordinateShares W 1 d).comp (Measurable.of_eval fun _ ↦ measurable_id))

def BulkPeriodicOrderedAnchorConstantWidthDirectionLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W : ℕ) (L : ℕ → ℕ), ∀ hW : 1 ≤ W, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio W (W * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : ℕ → Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site W (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos hW (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W * L n : ℕ) : ℝ) * bulkMeanDensityLimit W (z n))
      Tendsto (fun n ↦ periodicProjectedOrderedAnchorDirectionLaw (L := L n) left (s n) (z n)
        (measurable_id : Measurable (id : (Fin W → ℝ) → _))) atTop
        (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
          (iidOrderedAnchorDirectionLaw (sphericalSingleAnchorDirectionLaw W))))

theorem bulkPeriodicOrderedAnchorConstantWidthDirectionLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedAnchorConstantWidthDirectionLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz left
  apply tendsto_periodicProjectedOrderedAnchorDirectionLaw hFull hWeak hδ hδ' (fun _ ↦ W) L (fun _ ↦ hW)
    hL hN hScale z hz left (D := fun _ ↦ id) (fun _ ↦ measurable_id)
  intro m
  have hEq : observationLaw (sphericalFamilyCoordinateShareLaw W m)
      (Measurable.of_eval fun i : Fin m ↦ measurable_id.comp (measurable_pi_apply i)) =
      iidAnchorDirectionPrefixLaw m (sphericalSingleAnchorDirectionLaw W) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (sphericalFamilyCoordinateShareLaw W m).map id = sphericalFamilyCoordinateShareLaw W m
    exact Measure.map_id
  simp_rw [hEq]
  exact tendsto_const_nhds

def BulkPeriodicOrderedAnchorGrowingWidthCoordinateLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (d : ℕ) (left : ℕ → Bool),
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ periodicProjectedOrderedAnchorDirectionLaw (L := L n) left (s n) (z n)
        (measurable_scaledLeadingAnchorShares (W n) d)) atTop
        (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
          (iidOrderedAnchorDirectionLaw (independentUnitExpAnchorDirectionLaw d))))

theorem bulkPeriodicOrderedAnchorGrowingWidthCoordinateLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedAnchorGrowingWidthCoordinateLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz d left
  apply tendsto_periodicProjectedOrderedAnchorDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    left (fun n ↦ measurable_scaledLeadingAnchorShares (W n) d)
  intro m
  exact tendsto_sphericalFamilyScaledLeadingCoordinateShareLaw W hGrow m d

end NHBandPoisson
