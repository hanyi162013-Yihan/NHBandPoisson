module

public import NHBandPoisson.CrossoverPhysicalSpatialPinnedSource
public import NHBandPoisson.GinibreRingResidualInModes

/-! Blockwise scalar shifts preserve the physical source on the
normal columns in the cycle-mode coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ
local notation "P" => F × F
local notation "A" => (P × Fin l) ⊕ P
local notation "X" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

theorem ginibrePhysicalFrame_spatialResidual_and_volterra_in_modes (hL : 3 ≤ l + 1)
    (x : X) (B D : M) (a : J → ℂ) (ε : ℝ) :
    let H := ginibreFramePhysicalPrefix x
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let e := ginibreCycleModeToRingIndex l P
    let S := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
    let N : Matrix A P ℂ := S * ginibreCycleNormalColumns l
    let D₀ := S * ginibreFlavoredCycleDifference l * S⁻¹
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let R := (ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)).submatrix e e
    let M₀ := (ginibreRingSpatialResidualBySite V B D a ε).submatrix e e
    (M₀ * N = N * ((1 : M) ⊗ₖ ((ε : ℂ) • D) - ((ε : ℂ) • B) ⊗ₖ (1 : M))) ∧
      (∃ C : Matrix P A ℂ, R * D₀ = 1 + N * C) := by
  intro H V e S N D₀ f R M₀
  refine ⟨?_, (ginibrePhysicalFrame_residual_and_volterra_in_modes hL x (0 : M) 0 0).2⟩
  let G := ginibreRingSpatialResidualBySite V B D a ε
  let V₀ := ginibreRingCausalAmplitude V
  let K := (1 : M) ⊗ₖ ((ε : ℂ) • D) - ((ε : ℂ) • B) ⊗ₖ (1 : M)
  have hN : V₀.submatrix e id = N := ginibreRingAmplitudeFrame_in_modes H
  have hC (i : J) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL H (ginibreFramePhysicalPrefix_isUnit_det x)
      (ginibreRingFrameNormalScale_ne_zero l) i
  have hK : (ε : ℂ) • crossoverTensorSource D B = K := by
    unfold K crossoverTensorSource
    rw [smul_sub, Matrix.kronecker_smul, Matrix.smul_kronecker]
  have hG : G * V₀ = V₀ * K := by
    have h := ginibreRingSpatialResidualBySite_mul_causalAmplitude V B D a ε hC
    rw [hK] at h
    exact h
  change (G.submatrix e e) * N = N * K
  calc
    (G.submatrix e e) * N = (G * V₀).submatrix e id := by
      rw [Matrix.submatrix_mul G V₀ e e id e.bijective, hN]
    _ = (V₀ * K).submatrix e id := congrArg (fun G₀ => G₀.submatrix e id) hG
    _ = N * K := by
      rw [Matrix.submatrix_mul V₀ K e id id Function.bijective_id, hN, Matrix.submatrix_id_id]

end NHBandPoisson
