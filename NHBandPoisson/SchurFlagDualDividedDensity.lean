module

public import NHBandPoisson.SchurFlagRingDuality
public import NHBandPoisson.SchurFlagFiniteFormula

/-! Inserting the finite Gaussian duality into the actual Schur flag coarea density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "I" => Fin L × (Fin k × Fin k)

def schurFlagDualDividedDensity (d : R ≃ Site W L) (z : Z) : ℝ≥0∞ :=
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k * ((W : ℝ)/Real.pi) ^ (k*(k+m))) *
    ∫⁻ v : P, ∫⁻ u,
      (let Q := schurFlagUnitaryColumns u
       let A := schurFlagUpperOfSpectral z v
       ENNReal.ofReal (Real.exp (-(W : ℝ) * schurFlagRingSchurCost d Q A) /
          ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re ^ W) *
         ENNReal.ofReal (∫ ξ : I → ℂ, (schurFlagRingGinibreDualityMatrix d u z v ξ).det
           ∂Measure.pi (fun _ : I ↦ circularGaussian (2*(W : ℝ≥0))⁻¹)).re) ∂complexUnitaryHaar R

theorem schurFlagFiniteDividedDensity_eq_dual
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (z : Z) :
    schurFlagFiniteDividedDensity d q z = schurFlagDualDividedDensity d z := by
  unfold schurFlagFiniteDividedDensity schurFlagDualDividedDensity
  dsimp only
  congr 1
  apply lintegral_congr
  intro v
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero
    (schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q)] with u hu
  rw [schurFlagHaarDetMoment_eq_ginibreDuality d q hW u z v hu]

/-- The actual factorial intensity with the finite dual Gaussian expectation in its density. -/
theorem bandSpectralFactorialIntensity_eq_withDensity_dualFlagFormula
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W) :
    let d := schurFlagRingLayout h hkm
    bandSpectralFactorialIntensity (matrixLaw W L) k 1 0 = volume.withDensity
      (fun z : Z ↦ ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2) * schurFlagDualDividedDensity d z) := by
  intro d
  rw [bandSpectralFactorialIntensity_eq_withDensity_finiteFlagFormula h hkm hW hk]
  simp_rw [schurFlagFiniteDividedDensity_eq_dual _ _ hW]
  rfl

end NHBandPoisson
