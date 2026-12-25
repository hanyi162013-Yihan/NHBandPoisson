module

public import NHBandPoisson.CrossoverSpatialPinNormSections
public import NHBandPoisson.CrossoverSpatialDividedResponse

/-! Change of product order for absolute mass estimates on arbitrary
measurable cuts of the finite microscopic pin. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × (J[l]→G[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Ω[" k "," l "]" => X[k,l]×(I[k]×C[k,l])
local notation "Ω₀[" k "," l "]" => (X[k,l]×I[k])×C[k,l]

theorem lintegral_crossoverSpatialFrameStrictPinNorm_eq_image
    (k l W : ℕ) (ξ : F[k]→ℂ) (a : J[l]→ℂ) (S : Set Ω₀[k,l]) (hS : MeasurableSet S) :
    let e : Ω₀[k,l]≃ᵐΩ[k,l] := MeasurableEquiv.prodAssoc
    (∫⁻ z in S,ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a (e z)‖
      ∂(crossoverSpatialFrameStrictMeasure k l W).prod (crossoverSpatialFullRadialAngularMeasure k l W)) =
    crossoverSpatialPinNormMeasure k l W ξ a (e '' S) := by
  intro e
  have hm := measurePreserving_crossoverSpatialPinProductAssoc k l W
  have hImage : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  rw [crossoverSpatialPinNormMeasure,withDensity_apply _ hImage]
  exact hm.setLIntegral_comp_emb e.measurableEmbedding
    (fun z : Ω[k,l] ↦ ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a z‖) S

theorem integral_crossoverSpatialFrameStrictPinNorm_eq_image
    (k l W : ℕ) (ξ : F[k]→ℂ) (a : J[l]→ℂ) (S : Set Ω₀[k,l]) (hS : MeasurableSet S)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l W ξ a) (crossoverSpatialPinProductMeasure k l W)) :
    let e : Ω₀[k,l]≃ᵐΩ[k,l] := MeasurableEquiv.prodAssoc
    (∫ z in S,‖crossoverSpatialPinCoordinateWeight k l W ξ a (e z)‖
      ∂(crossoverSpatialFrameStrictMeasure k l W).prod (crossoverSpatialFullRadialAngularMeasure k l W)) =
    (crossoverSpatialPinNormMeasure k l W ξ a (e '' S)).toReal := by
  intro e
  have hm := measurePreserving_crossoverSpatialPinProductAssoc k l W
  have hNorm : IntegrableOn (fun z ↦ ‖crossoverSpatialPinCoordinateWeight k l W ξ a (e z)‖) S
      ((crossoverSpatialFrameStrictMeasure k l W).prod (crossoverSpatialFullRadialAngularMeasure k l W)) :=
    (hm.integrable_comp_of_integrable hInt).norm.integrableOn
  have hN := ofReal_integral_eq_lintegral_ofReal hNorm (ae_of_all _ fun _ ↦ norm_nonneg _)
  rw [lintegral_crossoverSpatialFrameStrictPinNorm_eq_image k l W ξ a S hS] at hN
  exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)).symm.trans (congrArg ENNReal.toReal hN)

end NHBandPoisson
