module

public import NHBandPoisson.CrossoverPhysicalSpatialSpecialFactor
public import NHBandPoisson.CrossoverArcSpatialProjectedInvariance
public import NHBandPoisson.CrossoverSpatialPinEnergy

/-! Blockwise amplitude gauges preserve the spatial special factor
and its Gaussian pin energy on the same complement. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix I F ℂ

theorem ginibreRingBlockScalar_invariant_of_amplitudeBlocks
    (G : ComplexUnitary I)
    (hE : ∀ i : J, G.val * ginibreRingAmplitudeBlock i * G.valᴴ = ginibreRingAmplitudeBlock i)
    (a : J → ℂ) :
    G.val * Matrix.diagonal (fun r : I => a r.1) * G.valᴴ = Matrix.diagonal (fun r : I => a r.1) := by
  have hDiag : Matrix.diagonal (fun r : I => a r.1) =
      ∑ i : J, a i • ginibreRingAmplitudeBlock i := by
    ext r s
    by_cases h : r = s
    · subst s
      simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        ginibreRingAmplitudeBlock, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [Matrix.sum_apply, Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul,
        ginibreRingAmplitudeBlock, mul_zero, Finset.sum_const_zero]
  rw [hDiag, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hE]

theorem ginibreRingSpatialSpecialRadialFactor_amplitude_gauge
    (G : ComplexUnitary I)
    (hE : ∀ i : J, G.val * ginibreRingAmplitudeBlock i * G.valᴴ = ginibreRingAmplitudeBlock i)
    (hΛ : ∀ i : J, G.val * ginibreRingAmplitudeActive i * G.valᴴ = ginibreRingAmplitudeActive i)
    (z : F → ℂ) (T : J → M) (a : J → ℂ) (ε : ℝ) (Q : V)
    (U : Matrix I (Fin ((k + 1) * l)) ℂ) (R : J → M) (Y : J → ComplexUnitary F) :
    ginibreRingSpatialSpecialRadialFactor z T a ε (G.val * Q) (G.val * U) R Y =
      ginibreRingSpatialSpecialRadialFactor z T a ε Q U R Y := by
  let D := Matrix.diagonal (fun i : I => -(ε : ℂ) * a i.1)
  have hD : G.val * D * G.valᴴ = D :=
    ginibreRingBlockScalar_invariant_of_amplitudeBlocks G hE (fun i => -(ε : ℂ) * a i)
  have hMean := ginibreSpatialProjectedFlagMean_ambientUnitary G ginibreRingAmplitudeBlock
    ginibreRingAmplitudeActive Q U U T D
  simp only [funext hE, funext hΛ, hD] at hMean
  have hB (i : J) : (G.val * U)ᴴ * ginibreRingAmplitudeBlock i * (G.val * U) =
      Uᴴ * ginibreRingAmplitudeBlock i * U := by
    conv_lhs => rw [← hE i]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G.valᴴ G.val, complexUnitary_conjTranspose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc G.valᴴ G.val, complexUnitary_conjTranspose_mul, Matrix.one_mul]
  have hC (i : J) :
      flagComplementCovariance (ginibreRingAmplitudeActive i) (G.val * Q) (G.val * U) =
        flagComplementCovariance (ginibreRingAmplitudeActive i) Q U := by
    simpa only [hΛ] using flagComplementCovariance_ambientUnitary G (ginibreRingAmplitudeActive i) Q U
  change (ginibreFormalSpecialMatrix _ (ginibreSpatialProjectedFlagMean _ _ (G.val * Q) (G.val * U) (G.val * U) T D)
      z _ _ _ _).det =
    (ginibreFormalSpecialMatrix _ (ginibreSpatialProjectedFlagMean _ _ Q U U T D) z _ _ _ _).det
  rw [hMean]
  congr 1
  simp only [hB, hC]

theorem ginibreSpatialMeanCost_amplitude_gauge
    (G : ComplexUnitary I)
    (hE : ∀ i : J, G.val * ginibreRingAmplitudeBlock i * G.valᴴ = ginibreRingAmplitudeBlock i)
    (hΛ : ∀ i : J, G.val * ginibreRingAmplitudeActive i * G.valᴴ = ginibreRingAmplitudeActive i)
    (Q : V) (T : J → M) :
    ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive (G.val * Q) T =
      ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T := by
  have hCov (i : J) :
      flagConstraintCovariance (ginibreRingAmplitudeActive i) (G.val * Q) =
        flagConstraintCovariance (ginibreRingAmplitudeActive i) Q := by
    simpa only [hΛ] using flagConstraintCovariance_ambientUnitary G (ginibreRingAmplitudeActive i) Q
  have hMass (i : J) : (G.val * Q)ᴴ * ginibreRingAmplitudeBlock i * (G.val * Q) =
      Qᴴ * ginibreRingAmplitudeBlock i * Q := by
    simpa only [flagConstraintCovariance, hE] using flagConstraintCovariance_ambientUnitary G
      (ginibreRingAmplitudeBlock i) Q
  simp only [ginibreSpatialMeanCost, hCov, hMass]

end NHBandPoisson
