module

public import NHBandPoisson.CrossoverConeBridgeTimeSlice

/-! An interior time of the identity-to-identity bridge has density
equal to the product of its two heat transitions divided by the return density. -/

public noncomputable section

open Function Matrix MeasureTheory
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])

private def crossoverConeReturnDensityRatio (k : ℕ) (R T : ℝ) (P : P[k+1]) : ℝ≥0∞ :=
  crossoverConeHeatTransitionDensity k R P 1 / crossoverConeIdentityHeatDensity k T 1

private def crossoverConeReturnDensityRatioAmbient (k : ℕ) (R T : ℝ) : M[k+1] → ℝ≥0∞ :=
  Function.extend Subtype.val (crossoverConeReturnDensityRatio k R T) (fun _ ↦ 0)

private theorem crossoverConeReturnDensityRatioAmbient_val (k : ℕ) (R T : ℝ) (P : P[k+1]) :
    crossoverConeReturnDensityRatioAmbient k R T P.val = crossoverConeReturnDensityRatio k R T P :=
  Subtype.val_injective.extend_apply _ _ P

private theorem measurable_crossoverConeReturnDensityRatioAmbient (k : ℕ) (R T : ℝ) :
    Measurable (crossoverConeReturnDensityRatioAmbient k R T) := by
  have hEmb : MeasurableEmbedding (Subtype.val : P[k+1] → M[k+1]) :=
    MeasurableEmbedding.subtype_coe (measurableSet_crossoverPositiveCone (k+1))
  have h : Measurable (crossoverConeReturnDensityRatio k R T) :=
    (measurable_crossoverConeHeatTransitionDensity_left k R 1).div measurable_const
  exact hEmb.measurable_extend h measurable_const

def crossoverConeBridgeInvariantTimeSliceDensity (k : ℕ) (S R T : ℝ) (Q : M[k+1]) : ℝ≥0∞ :=
  crossoverConeIdentityHeatDensity k S Q * crossoverConeReturnDensityRatioAmbient k R T Q

theorem crossoverConeBridgeInvariantTimeSliceDensity_val (k : ℕ) (S R T : ℝ) (P : P[k+1]) :
    crossoverConeBridgeInvariantTimeSliceDensity k S R T P.val =
      crossoverConeIdentityHeatDensity k S P.val *
        (crossoverConeHeatTransitionDensity k R P 1 / crossoverConeIdentityHeatDensity k T 1) := by
  unfold crossoverConeBridgeInvariantTimeSliceDensity
  rw [crossoverConeReturnDensityRatioAmbient_val]
  rfl

theorem map_crossoverPinnedWeylConeBridgeLaw_at_time_invariantDensity {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ p u) =
      (crossoverConeInvariantVolume k).withDensity (crossoverConeBridgeInvariantTimeSliceDensity k S R T) := by
  intro S R
  let I := crossoverConeDiagonalState (0:V[k+1])
  let μ := crossoverFreeWeylConeKernel S k I
  let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
  let g := crossoverConeReturnDensityRatioAmbient k R T
  let w := crossoverConeReturnDensityRatio k R T
  let ν := crossoverConeInvariantVolume k
  have hg : Measurable g := measurable_crossoverConeReturnDensityRatioAmbient k R T
  have hV := measurable_crossoverConeIdentityHeatDensity k S
  have hμ : μ.map Subtype.val = ν.withDensity (crossoverConeIdentityHeatDensity k S) := by
    unfold μ ν I
    rw [map_val_crossoverFreeWeylConeKernel_identity hS k,
      crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw hS k]
    exact crossoverConeIdentityHeatOrbitalLaw_eq_withDensity hS k
  have hW : g ∘ (Subtype.val : P[k+1] → M[k+1]) = w :=
    funext (crossoverConeReturnDensityRatioAmbient_val k R T)
  rw [map_crossoverPinnedWeylConeBridgeLaw_at_time_heat hT k u hu₀ hu₁]
  change (μ.withDensity w).map Subtype.val = _
  rw [← hW]
  change (μ.withDensity (fun P : P[k+1] ↦ g P.val)).map Subtype.val = _
  rw [map_withDensity_comp_measurable μ measurable_subtype_coe hg,hμ,← withDensity_mul ν hV hg]
  rfl

end NHBandPoisson
