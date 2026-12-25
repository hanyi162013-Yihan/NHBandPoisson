module

public import NHBandPoisson.SchurFlagHaarIntensityDensity
public import NHBandPoisson.SchurFlagRingBlockNormalization

/-! The block trace form of the finite Schur flag intensity formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ

def schurFlagFiniteDividedDensity (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (z : Z) : ℝ≥0∞ :=
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  let S := schurFlagReindexedRingSupport d
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k * ((W : ℝ)/Real.pi) ^ (k*(k+m))) *
    ∫⁻ v : P, ∫⁻ u,
      (let Q := schurFlagUnitaryColumns u
       let A := schurFlagUpperOfSpectral z v
       ENNReal.ofReal (Real.exp (-(W : ℝ) * schurFlagRingSchurCost d Q A) /
          ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re ^ W) *
         schurFlagHaarDetMoment S q σ u z v) ∂complexUnitaryHaar R

theorem schurFlagHaarPhysicalDensity_eq_finiteFlagFormula
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (hN : k+m = L*W) (z : Z) :
    schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q ((6 * (W : ℝ≥0))⁻¹) z =
      ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) * schurFlagFiniteDividedDensity d q z := by
  let a := schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  let S := schurFlagReindexedRingSupport d
  let c := ENNReal.ofReal (((W : ℝ)/Real.pi) ^ (k*(k+m)))
  let V := ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2)
  let f (u : ComplexUnitary R) (v : P) :=
    let Q := schurFlagUnitaryColumns u
    let A := schurFlagUpperOfSpectral z v
    ENNReal.ofReal (Real.exp (-(W : ℝ) * schurFlagRingSchurCost d Q A) /
          ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re ^ W) *
       schurFlagHaarDetMoment S q σ u z v
  have hI (v : P) : (∫⁻ u, schurFlagHaarDividedWeight S q σ u z v ∂complexUnitaryHaar R) =
      c * ∫⁻ u, f u v ∂complexUnitaryHaar R := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_haarFlag_rowPivots_ne_zero a] with u hu
    unfold schurFlagHaarDividedWeight f
    rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q hW _ _ hu,← hN]
    rw [mul_div_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ ((W : ℝ) / Real.pi)^(k*(k+m)))]
    change (c * _) * _ = c * (_ * _)
    exact mul_assoc _ _ _
  let K := ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k)
  change K * (V * ∫⁻ v : P, ∫⁻ u, schurFlagHaarDividedWeight S q σ u z v ∂complexUnitaryHaar R) =
    V * schurFlagFiniteDividedDensity d q z
  have hEq : (∫⁻ v : P, ∫⁻ u, schurFlagHaarDividedWeight S q σ u z v ∂complexUnitaryHaar R) =
      ∫⁻ v : P, c * ∫⁻ u, f u v ∂complexUnitaryHaar R := lintegral_congr hI
  rw [hEq,lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  unfold schurFlagFiniteDividedDensity
  rw [ENNReal.ofReal_mul (by unfold schurFlagReferenceVolumeFactor; positivity)]
  change ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) * (V * (c * ∫⁻ v, ∫⁻ u, f u v ∂complexUnitaryHaar R)) =
    V * ((ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) * c) *
      ∫⁻ v, ∫⁻ u, f u v ∂complexUnitaryHaar R)
  ac_rfl

/-- Proposition 10.2, as a density of the actual factorial intensity.
The divided integral is defined also at repeated diagonal arguments. -/
theorem bandSpectralFactorialIntensity_eq_withDensity_finiteFlagFormula
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W) :
    let d := schurFlagRingLayout h hkm
    let q := schurFlagRingPivots d hk
    bandSpectralFactorialIntensity (matrixLaw W L) k 1 0 = volume.withDensity
      (fun z : Z ↦ ENNReal.ofReal (‖(Matrix.vandermonde z).det‖ ^ 2) * schurFlagFiniteDividedDensity d q z) := by
  intro d q
  rw [bandSpectralFactorialIntensity_eq_withDensity_haarSchur h hkm hW hk]
  congr 1
  funext z
  exact schurFlagHaarPhysicalDensity_eq_finiteFlagFormula d q hW (hkm.trans h.symm) z

end NHBandPoisson
