module

public import NHBandPoisson.CrossoverConeActualRadialBridgePair

/-! The normalized strict chamber bridge transitions and the confluent
identity entrance satisfy the time-inhomogeneous composition laws. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

set_option maxHeartbeats 2300000 in
theorem map_crossoverConeHeatBridgeKernel_comp_positiveChamberReadout {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ) (P : P[k+1]) :
    let I := crossoverConeDiagonalState (0:V[k+1])
    let A := crossoverConeHeatBridgeKernel k S (R+U) I
    let B := crossoverConeHeatBridgeKernel k R U I
    let C := crossoverConePositiveChamberReadout k
    ((B ∘ₖ A) P).map C = ((A P).map C).bind (crossoverConeWeylChamberBridgeKernel k hR U) := by
  intro I A B C
  let K := crossoverConeWeylChamberBridgeKernel k hR U
  have hA : IsMarkovKernel A := isMarkovKernel_crossoverConeHeatBridgeKernel hS (add_pos hR hU) k I
  have hB : IsMarkovKernel B := isMarkovKernel_crossoverConeHeatBridgeKernel hR hU k I
  have hC : Measurable C := measurable_crossoverConePositiveChamberReadout k
  have hK : IsMarkovKernel K := isMarkovKernel_crossoverConeWeylChamberBridgeKernel hR hU k
  have hStrict : ∀ᵐ Q ∂A P, StrictMono (crossoverConeSortedLogSpectrum Q.val) := by
    unfold A
    rw [crossoverConeHeatBridgeKernel_apply]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_crossoverFreeWeylConeKernel_strictLogSpectrum hS k P)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hC]
  change (∫⁻ Q, (f ∘ C) Q ∂(B ∘ₖ A) P) = ∫⁻ z, f z ∂((A P).map C).bind K
  rw [Kernel.lintegral_comp _ _ P (hf.comp hC),
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  let g (y : Y[k+1]) := ∫⁻ z, f z ∂K y
  have hg : Measurable g := hf.lintegral_kernel
  change (∫⁻ Q, ∫⁻ W, f (C W) ∂B Q ∂A P) = ∫⁻ y, g y ∂(A P).map C
  rw [lintegral_map hg hC]
  apply lintegral_congr_ae
  filter_upwards [hStrict] with Q hQ
  change (∫⁻ W, f (C W) ∂B Q) = ∫⁻ z, f z ∂K (C Q)
  rw [← lintegral_map hf hC,
    map_crossoverConeHeatBridgeKernel_positiveChamberReadout hR hU k Q hQ]

set_option maxHeartbeats 1800000 in
theorem crossoverConeWeylChamberBridgeKernel_semigroup {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ) :
    crossoverConeWeylChamberBridgeKernel k hR U ∘ₖ
        crossoverConeWeylChamberBridgeKernel k hS (R+U) =
      crossoverConeWeylChamberBridgeKernel k (add_pos hS hR) U := by
  ext y : 1
  let I := crossoverConeDiagonalState (0:V[k+1])
  let P := crossoverConeDiagonalState y.val
  let C := crossoverConePositiveChamberReadout k
  have hP : crossoverConeSortedLogSpectrum P.val = y.val :=
    crossoverConeSortedLogSpectrum_diagonal y.property
  have hStrict : StrictMono (crossoverConeSortedLogSpectrum P.val) := hP ▸ y.property
  have hY : crossoverConePositiveChamberReadout k P = y := by
    apply Subtype.ext
    unfold crossoverConePositiveChamberReadout
    rw [crossoverConeChamberReadout_val hStrict,hP]
  have h := map_crossoverConeHeatBridgeKernel_comp_positiveChamberReadout hS hR hU k P
  change ((crossoverConeHeatBridgeKernel k R U I ∘ₖ crossoverConeHeatBridgeKernel k S (R+U) I) P).map C =
    ((crossoverConeHeatBridgeKernel k S (R+U) I P).map C).bind
      (crossoverConeWeylChamberBridgeKernel k hR U) at h
  rw [crossoverConeHeatBridgeKernel_semigroup hS hR hU k I,
    map_crossoverConeHeatBridgeKernel_positiveChamberReadout (add_pos hS hR) hU k P hStrict,
    map_crossoverConeHeatBridgeKernel_positiveChamberReadout hS (add_pos hR hU) k P hStrict,hY] at h
  rw [Kernel.comp_apply]
  exact h.symm

set_option maxHeartbeats 1200000 in
theorem bind_crossoverConeWeylChamberBridgeEntrance {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ) :
    (crossoverConeWeylChamberBridgeEntrance k hS (R+U)).bind
        (crossoverConeWeylChamberBridgeKernel k hR U) =
      crossoverConeWeylChamberBridgeEntrance k (add_pos hS hR) U := by
  let I := crossoverConeDiagonalState (0:V[k+1])
  let C := crossoverConePositiveChamberReadout k
  have h := map_crossoverConeHeatBridgeKernel_comp_positiveChamberReadout hS hR hU k I
  change ((crossoverConeHeatBridgeKernel k R U I ∘ₖ crossoverConeHeatBridgeKernel k S (R+U) I) I).map C =
    ((crossoverConeHeatBridgeKernel k S (R+U) I I).map C).bind
      (crossoverConeWeylChamberBridgeKernel k hR U) at h
  rw [crossoverConeHeatBridgeKernel_semigroup hS hR hU k I,
    map_crossoverConeHeatBridgeKernel_identity_positiveChamberReadout (add_pos hS hR) hU k,
    map_crossoverConeHeatBridgeKernel_identity_positiveChamberReadout hS (add_pos hR hU) k] at h
  exact h.symm

end NHBandPoisson
