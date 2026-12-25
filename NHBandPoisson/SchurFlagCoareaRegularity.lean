module

public import NHBandPoisson.SchurFlagConeAnchor
public import NHBandPoisson.SchurFlagDividedContinuity

/-! Finiteness and continuous extension of the Schur flag formula in Proposition 10.2. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_schurFlagHaarCovarianceReciprocal_ne_top {W L k m w : ℕ}
    (d : Fin k ⊕ Fin m ≃ Site W L) (hL : 3 ≤ L) (hw : 6*w ≤ W) (hkw : k ≤ 2*w)
    (hSize : Module.finrank ℝ (HermitianMatrixCoordinates k) < w+k) :
    (∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂complexUnitaryHaar (Fin k ⊕ Fin m)) ≠ ⊤ := by
  rw [lintegral_schurFlagHaarCovarianceReciprocal_eq_wishart hL d]
  cases L with
  | zero => omega
  | succ n =>
    have hkW : k ≤ W := by omega
    let p := W-k
    have hp : k+p = W := Nat.add_sub_of_le hkW
    have hN : k ≤ (k+p)*(n+1) := by rw [hp]; exact hkW.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hw' : 6*w ≤ k+p := hp ▸ hw
    rw [← hp,lintegral_schurFlagWishartCovarianceReciprocal_eq_coneAction (n+1) k p]
    apply ENNReal.mul_ne_top (ENNReal.pow_ne_top (complexWishartDensityConstant_ne_top k p))
    exact lintegral_schurFlagConeAction_anchor_ne_top (k+p) w ((k+p)*(n+1)) n hw' hkw hSize hN

def schurFlagRegularityMinWidth (k : ℕ) : ℕ :=
  6*(Module.finrank ℝ (HermitianMatrixCoordinates k)+k+1)

/-- Proposition 10.2 including the divided density at all collision arguments. -/
theorem bandSpectralFactorialIntensity_finite_continuous_flagFormula
    {W L n k m : ℕ} (h : L*W = n+1) (hkm : k+m = n+1) (hL : 3 ≤ L)
    (hW : schurFlagRegularityMinWidth k ≤ W) :
    ∃ J : (Fin k → ℂ) → ℝ,
      (∀ z, 0 ≤ J z) ∧ Continuous J ∧
      (∃ hk : k ≤ W, ∀ z,
        let d := schurFlagRingLayout h hkm
        let q := schurFlagRingPivots d hk
        ENNReal.ofReal (J z) = schurFlagFiniteDividedDensity d q z) ∧
      bandSpectralFactorialIntensity (matrixLaw W L) k 1 0 =
        volume.withDensity (fun z ↦ ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2 * J z)) := by
  let w := Module.finrank ℝ (HermitianMatrixCoordinates k)+k+1
  have hw : 6*w ≤ W := hW
  have hW₀ : 0 < W := by dsimp [w] at hw; omega
  have hkW : k ≤ W := by dsimp [w] at hw; omega
  have hkw : k ≤ 2*w := by dsimp [w]; omega
  have hSize : Module.finrank ℝ (HermitianMatrixCoordinates k) < w+k := by dsimp [w]; omega
  let d := schurFlagRingLayout h hkm
  let q := schurFlagRingPivots d hkW
  have hH := lintegral_schurFlagHaarCovarianceReciprocal_ne_top d hL hw hkw hSize
  let f := schurFlagFiniteDividedDensity d q
  have hf : ∀ z, f z ≠ ⊤ := schurFlagFiniteDividedDensity_ne_top_of_HaarMoment d q hW₀ hH
  have hC : Continuous f := continuous_schurFlagFiniteDividedDensity_of_HaarMoment d q hW₀ hH
  let J (z : Fin k → ℂ) := (f z).toReal
  have hJ : Continuous J := continuous_iff_continuousAt.mpr fun z ↦
    (ENNReal.continuousAt_toReal (hf z)).comp hC.continuousAt
  refine ⟨J,fun _ ↦ ENNReal.toReal_nonneg,hJ,⟨hkW,fun z ↦ ENNReal.ofReal_toReal (hf z)⟩,?_⟩
  rw [bandSpectralFactorialIntensity_eq_withDensity_finiteFlagFormula h hkm hW₀ hkW]
  congr 1
  funext z
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  exact congrArg (fun t ↦ ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2)*t)
    (ENNReal.ofReal_toReal (hf z)).symm

end NHBandPoisson
