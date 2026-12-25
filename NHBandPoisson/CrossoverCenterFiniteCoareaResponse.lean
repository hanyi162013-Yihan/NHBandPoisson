module

public import NHBandPoisson.CrossoverSpatialPinResponseNonnegative
public import NHBandPoisson.CrossoverSpatialMarkedDensityInvariance

/-! The finite divided Schur response at the constant mark is the
normalized full complex pin integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m

set_option maxHeartbeats 4500000 in
theorem crossoverSpatialFiniteDividedHaarTest_one_eq_integral (k l m p : ℕ) (hp : 0<p)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3≤l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ≠⊤)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    let W := (k+1)+p
    let N := W*(l+1)
    (crossoverSpatialFiniteDividedHaarTest k l m p d ξ a 1:ℂ) =
      ((crossoverSpatialCenteredDividedPrefactor k l p / ginibreMicroscopicDividedScale (k+1) N:ℝ):ℂ) *
        ∫ z,crossoverSpatialPinCoordinateWeight k l W ξ a z ∂crossoverSpatialPinProductMeasure k l W := by
  intro W N
  rw [crossoverSpatialFiniteDividedHaarTest_eq_calibrated k l m p hp d hL hMass₀ hMassF ξ a 1
    measurable_const hInt]
  unfold crossoverSpatialCalibratedDividedResponseTest
  change ((crossoverSpatialCenteredDividedPrefactor k l p / ginibreMicroscopicDividedScale (k+1) N *
    (crossoverSpatialDividedResponseTest k l W ξ a 1).toReal:ℝ):ℂ) = _
  let I := ∫ z,crossoverSpatialPinCoordinateWeight k l W ξ a z ∂crossoverSpatialPinProductMeasure k l W
  have hNonneg : 0≤I := integral_crossoverSpatialPinCoordinateWeight_nonneg hp d hL hMass₀ hMassF ξ a hInt
  obtain ⟨hRe,hIm⟩ := Complex.nonneg_iff.mp hNonneg
  rw [crossoverSpatialDividedResponseTest_one_eq_integral_re hp d hL hMass₀ hMassF ξ a hInt,
    ENNReal.toReal_ofReal hRe,Complex.ofReal_mul]
  congr 1
  exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hIm)

end NHBandPoisson
