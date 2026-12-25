module

public import NHBandPoisson.CrossoverSpatialFullRadialAngularMeasure

/-! Exact spatial pin weights in the original strict Schur coordinates
and their expression after the microscopic change of variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])

def crossoverSpatialPhysicalStrictPinWeight {k l : ℕ} (W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ)
    (t : P[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → U[k]) : ℂ :=
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
  let A := schurFlagUpperOfSpectral z t
  let B (i : J[l]) := A-((ε:ℂ)*a i) • (1:M[k])
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  (∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) R Y i ^ (W-(k+1))) *
      (Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V B):ℂ) *
        (ginibreRingSpatialSpecialRadialFactor z B a ε V U R Y/Δ)

theorem crossoverSpatialPhysicalStrictPinWeight_eq_microscopic {k l : ℕ} (W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (u : P[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → U[k]) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    crossoverSpatialPhysicalStrictPinWeight W x U z a ε ((ε:ℂ) • u) R Y =
      crossoverSpatialPhysicalPinWeight W x U ξ (schurFlagUpperOfSpectral ξ u) a R Y := by
  intro ε z
  have hB (i : J[l]) : schurFlagUpperOfSpectral z ((ε:ℂ) • u)-((ε:ℂ)*a i) • (1:M[k]) =
      (ε:ℂ) • (schurFlagUpperOfSpectral ξ u-a i • (1:M[k])) := by
    rw [show schurFlagUpperOfSpectral z ((ε:ℂ) • u) = (ε:ℂ) • schurFlagUpperOfSpectral ξ u from
      schurFlagUpperOfSpectral_scale _ ξ u, smul_sub, smul_smul]
  have hz (i : J[l]) : (fun j ↦ z j-(ε:ℂ)*a i) = fun j ↦ (ε:ℂ)*(ξ j-a i) := by
    funext j
    exact (mul_sub _ _ _).symm
  dsimp only [crossoverSpatialPhysicalStrictPinWeight, crossoverSpatialPhysicalPinWeight]
  simp only [hB,hz]
  rfl

theorem ofReal_norm_crossoverSpatialPhysicalStrictPinWeight {k l : ℕ} (W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ)
    (t : P[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → U[k]) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
    let B (i : J[l]) := schurFlagUpperOfSpectral z t-((ε:ℂ)*a i) • (1:M[k])
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    ENNReal.ofReal ‖crossoverSpatialPhysicalStrictPinWeight W x U z a ε t R Y‖ =
      ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock
        ginibreRingAmplitudeActive V B))) *
        ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) R Y i ^ (W-(k+1))‖ *
          ‖ginibreRingSpatialSpecialRadialFactor z B a ε V U R Y/Δ‖) := by
  intro V Δ B z'
  let e := Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V B)
  let g := ∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) R Y i ^ (W-(k+1))
  let d := ginibreRingSpatialSpecialRadialFactor z B a ε V U R Y/Δ
  rw [← neg_mul]
  change ENNReal.ofReal ‖(g*(e:ℂ))*d‖ = ENNReal.ofReal e * ENNReal.ofReal (‖g‖*‖d‖)
  have he : 0 ≤ e := Real.exp_nonneg _
  rw [← ENNReal.ofReal_mul he]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg he]
  congr 1
  ac_rfl

end NHBandPoisson
