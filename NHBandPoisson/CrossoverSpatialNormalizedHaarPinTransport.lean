module

public import NHBandPoisson.CrossoverSpatialHaarPinTransport
public import NHBandPoisson.SchurFlagHaarRank

/-! Exact normalization of the centered Gaussian pin allows tests of
the finite Haar flag to be read from the normalized true frame law. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

def crossoverSpatialCenteredHaarPinNormalization (k l p : ℕ) : ℝ≥0∞ :=
  let W := (k+1)+p
  let N := W*(l+1)
  let C := (complexWishartDensityConstant (k+1) p)^(l+1)*
    (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
  let Z := ginibreFrameTangentFreePartition (k+1) l 0 W
  let m := ginibreFrameTrueTangentMeasure k l W 0 univ
  ENNReal.ofReal (((W:ℝ)/Real.pi)^((k+1)*((l+1)*W)))*(C*Z*m)

set_option maxHeartbeats 7600000 in
theorem map_crossoverSpatialCenteredHaarPin_eq_normalized_tangent_gram (k l m p : ℕ)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3 ≤ l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ 0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤) :
    let W := (k+1)+p
    let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let B (u : ComplexUnitary R[k,m]) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    let A (x : X[k,l]) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    ((complexUnitaryHaar R[k,m]).withDensity
      (fun u ↦ schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) 0)).map B =
      crossoverSpatialCenteredHaarPinNormalization k l p •
        (ginibreFrameNormalizedTrueTangentMeasure k l W 0).map A := by
  intro W q σ B A
  let μ := complexUnitaryHaar R[k,m]
  let ν := ginibreFrameTrueTangentMeasure k l W 0
  let ν₀ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
  let N := W*(l+1)
  let C := (complexWishartDensityConstant (k+1) p)^(l+1)*
    (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
  let Z := ginibreFrameTangentFreePartition (k+1) l 0 W
  let A₀ := ENNReal.ofReal (((W:ℝ)/Real.pi)^((k+1)*((l+1)*W)))
  let R₀ := schurFlagHaarCovarianceReciprocal d
  let D₀ (u : ComplexUnitary R[k,m]) := schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) 0
  have hW : 0 < W := by unfold W; omega
  have hB : Measurable B := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hA : Measurable A := measurable_ginibreNormalizeSchurMassField.comp
    (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout)
  have hAe : D₀ =ᵐ[μ] A₀ • R₀ := by
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q)] with u hu
    have h := schurFlagRingSpatialConstraintDensity_eq_HaarCovarianceReciprocal d q hW u 0 hu
    dsimp only at h
    simp only [ginibreSpatialMeanCost,Pi.zero_apply,Matrix.conjTranspose_zero,Matrix.zero_mul,
      Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero,mul_zero,Real.exp_zero,
      ENNReal.ofReal_one,mul_one] at h
    exact h
  have hν : ν = ν univ • ν₀ := by
    change ν = ν univ • (ν univ)⁻¹ • ν
    rw [smul_smul,ENNReal.mul_inv_cancel hMass₀ hMassF,one_smul]
  have hMap : ν.map A = ν univ • ν₀.map A := by
    nth_rw 1 [hν]
    exact Measure.map_smul _ hA.aemeasurable
  change (μ.withDensity D₀).map B = (A₀*(C*Z*ν univ)) • ν₀.map A
  rw [withDensity_congr_ae hAe, withDensity_smul _ (measurable_schurFlagHaarCovarianceReciprocal d),
    Measure.map_smul A₀ hB.aemeasurable, map_schurFlagHaarCovarianceReciprocal_eq_centered_tangent_gram k l m p d hL]
  change A₀ • ((C*Z) • ν.map A) = _
  rw [hMap,smul_smul,smul_smul,mul_assoc A₀]

end NHBandPoisson
