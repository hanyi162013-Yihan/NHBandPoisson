module

public import NHBandPoisson.CrossoverCenterOrdinaryAngularSource
public import NHBandPoisson.CrossoverSourceCompactOrbitalAverage
public import NHBandPoisson.CrossoverCenterPhysicalSampledComparison

/-! The ordinary angular source reads the same anchored closed path as
the calibrated crossover border. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "P" => C(unitInterval,EuclideanSpace ℂ (F×F))

def crossoverCenterAnchoredAngularPath (a : U) (p : P) : C(unitInterval,M) :=
  (⟨fun q ↦ a.val * crossoverCompactAngularMatrix q,
    continuous_const.mul (continuous_crossoverCompactAngularMatrix (k := k+1))⟩ :
      C(EuclideanSpace ℂ (F×F),M)).comp p

theorem continuous_crossoverCenterAnchoredAngularPath (a : U) :
    Continuous (crossoverCenterAnchoredAngularPath a) :=
  ContinuousMap.continuous_postcomp _

def crossoverCenterAngularOrbitalTrace (a : U) (d : F → ℂ) (p : P) : C(unitInterval,ℂ) :=
  crossoverSourceCompactOrbitalReadout (Matrix.diagonal d) (crossoverCenterAnchoredAngularPath a p)

theorem continuous_crossoverCenterAngularOrbitalTrace (a : U) :
    Continuous (fun z : (F → ℂ) × P ↦ crossoverCenterAngularOrbitalTrace a z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let S (z : ((F → ℂ) × P) × unitInterval) := Matrix.diagonal z.1.1
  let V (z : ((F → ℂ) × P) × unitInterval) := crossoverCenterAnchoredAngularPath a z.1.2 z.2
  have hS : Continuous S := (continuous_fst.fst).matrix_diagonal
  have hV : Continuous V := ((continuous_crossoverCenterAnchoredAngularPath a).comp
    continuous_fst.snd).eval continuous_snd
  change Continuous (fun z ↦ ((V z)ᴴ * S z * V z * (S z)ᴴ).trace)
  exact (((hV.matrix_conjTranspose.matrix_mul hS).matrix_mul hV).matrix_mul
    hS.matrix_conjTranspose).matrix_trace

def crossoverCenterAngularContinuumAction (a : U) (d : F → ℂ) (p : P) : ℂ :=
  crossoverSourcePathIntegral (crossoverCenterAngularOrbitalTrace a d p)

theorem continuous_crossoverCenterAngularContinuumAction (a : U) :
    Continuous (fun z : (F → ℂ) × P ↦ crossoverCenterAngularContinuumAction a z.1 z.2) :=
  continuous_crossoverSourcePathIntegral.comp (continuous_crossoverCenterAngularOrbitalTrace a)

set_option maxHeartbeats 2500000 in
theorem crossoverCenterAngularOrbitalAverage_eq_gridAverage
    {l : ℕ} (a : U) (d : F → ℂ) (γ : Fin (l+1) → U) :
    crossoverCenterAngularOrbitalAverage d (ginibreClosedHeightReadout a γ) =
      crossoverSourceGridAverage l (crossoverCenterAngularOrbitalTrace a d
        (crossoverCompactBridgeInterpolatedPath l γ)) := by
  unfold crossoverCenterAngularOrbitalAverage crossoverSourceGridAverage
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = ((a.val * crossoverCompactAngularMatrix
    (crossoverCompactBridgeInterpolatedPath l γ (crossoverGridEndpoint l i.castSucc)))ᴴ *
      Matrix.diagonal d * (a.val * crossoverCompactAngularMatrix
        (crossoverCompactBridgeInterpolatedPath l γ (crossoverGridEndpoint l i.castSucc))) *
      (Matrix.diagonal d)ᴴ).trace
  rw [crossoverCompactAngularMatrix_at_grid]

set_option maxHeartbeats 3200000 in
theorem eventually_norm_crossoverCenterAngularOrbitalAverage_sub_on_compact
    (a : U) (K : Set ((F → ℂ) × P)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ d (γ : Fin (l+1) → U), (d,crossoverCompactBridgeInterpolatedPath l γ) ∈ K →
      ‖crossoverCenterAngularOrbitalAverage d (ginibreClosedHeightReadout a γ) -
        crossoverCenterAngularContinuumAction a d (crossoverCompactBridgeInterpolatedPath l γ)‖ ≤ ε := by
  let R (z : (F → ℂ) × P) := crossoverCenterAngularOrbitalTrace a z.1 z.2
  have hCont : Continuous R := continuous_crossoverCenterAngularOrbitalTrace a
  have hR := eventually_norm_crossoverSourceGridAverage_sub_le_on_compact (R '' K) (hK.image hCont) hε
  filter_upwards [hR] with l hl d γ hγ
  let q : (F → ℂ) × P := (d,crossoverCompactBridgeInterpolatedPath l γ)
  have hq : q ∈ K := hγ
  have h := hl (R q) (mem_image_of_mem R hq)
  rw [crossoverCenterAngularOrbitalAverage_eq_gridAverage]
  exact h


theorem norm_ginibreClosedHeightReadout_rotate_sub_entrywise_le
    {l : ℕ} (a : U) (γ : Fin (l+1) → U) (hγ : ginibreOrderedFinProduct γ = 1) (i : Fin (l+1)) :
    ginibreRadialEntryNorm ((ginibreClosedHeightReadout a γ (finRotate (l+1) i)).val -
      (ginibreClosedHeightReadout a γ i).val) ≤ ‖(γ i).val - 1‖ := by
  exact (ginibreRadialEntryNorm_le_l2 _).trans_eq (norm_ginibreClosedHeightReadout_rotate_sub a γ hγ i)

end NHBandPoisson
