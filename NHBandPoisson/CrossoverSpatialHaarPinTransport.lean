module

public import NHBandPoisson.CrossoverSpatialConstraintEnergy
public import NHBandPoisson.SchurFlagRingBlockNormalization
public import NHBandPoisson.GinibreSimplexTangentSignedIntegral

/-! The centered Haar pin measure has the exact positive-frame tangent
law after normalization. All source dependence is in the Gaussian pin. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "V[" k "," m "]" => Matrix R[k,m] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 5000000 in
theorem schurFlagRingSpatialConstraintDensity_eq_HaarCovarianceReciprocal {k l m W : ℕ}
    (d : R[k,m] ≃ Site W (l+1))
    (q : SchurFlagSupportedPivots (k := k+1) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : ComplexUnitary R[k,m]) (a : J[l] → M[k])
    (hu : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let E (i : J[l]) := schurFlagBlockProjection (fun r : R[k,m] ↦ (d r).1) i
    let Λ := schurFlagRingNormalizedProjection d
    let Q := schurFlagUnitaryColumns u
    schurFlagRingSpatialConstraintDensity d q σ Q a =
      ENNReal.ofReal (((W:ℝ)/Real.pi)^((k+1)*((l+1)*W))) *
        schurFlagHaarCovarianceReciprocal d u *
        ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreSpatialMeanCost E Λ Q a)) := by
  intro σ E Λ Q
  rw [schurFlagRingSpatialConstraintDensity_eq_zero_mul_exp_meanCost d q hW Q a hu]
  have hZero : schurFlagRingSpatialConstraintDensity d q σ Q 0 =
      schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) q σ Q 0 := by
    unfold schurFlagRingSpatialConstraintDensity schurFlagRowConstraintDensity
    simp only [Pi.zero_apply,Matrix.mul_zero,schurFlagSplitConstraint]
  rw [hZero]
  change schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) q
      ((6 * (W : ℝ≥0))⁻¹) Q 0 * _ = _
  rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q hW Q 0 hu]
  simp only [schurFlagRingSchurCost,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero,
    Complex.zero_re,Finset.sum_const_zero,mul_zero,Real.exp_zero,mul_one,schurFlagHaarCovarianceReciprocal]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]

theorem ginibreSchurSimplexMarkedDensity_zero {k l : ℕ} (W : ℕ)
    (y : Fin l → HermitianMatrixCoordinates (k+1)) :
    ginibreSchurSimplexMarkedDensity W 0 y = ginibreSchurSimplexDensity W y := by
  have h : ginibrePositiveFrameConeWeight (k:=k+1) (n:=l) W 0 = schurFlagConeActionWeight W := by
    funext A
    simp only [ginibrePositiveFrameConeWeight, schurFlagConeActionWeight, frameMassMarkedAction, zero_mul, add_zero]
  unfold ginibreSchurSimplexMarkedDensity ginibreSchurSimplexDensity
  rw [h]

set_option maxHeartbeats 8100000 in
theorem map_schurFlagHaarCovarianceReciprocal_eq_centered_tangent_gram (k l m p : ℕ)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3 ≤ l+1) :
    let W := (k+1)+p
    let N := W*(l+1)
    let C := (complexWishartDensityConstant (k+1) p)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let B (u : ComplexUnitary R[k,m]) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    let A (x : X[k,l]) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    ((complexUnitaryHaar R[k,m]).withDensity (schurFlagHaarCovarianceReciprocal d)).map B =
      (C*ginibreFrameTangentFreePartition (k+1) l 0 W) •
        (ginibreFrameTrueTangentMeasure k l W 0).map A := by
  intro W N C B A
  let R := ginibreFrameClosedAnchoredReadout (k:=k) (n:=l)
  let F₀ := ginibreNormalizeSchurMassField (k:=k+1) (l:=l) ∘ anchoredConeField
  let μ := ginibreFrameTrueTangentMeasure k l W 0
  let Z := ginibreFrameTangentFreePartition (k+1) l 0 W
  have hR : Measurable R := measurable_ginibreFrameClosedAnchoredReadout
  have hF₀ : Measurable F₀ := measurable_ginibreNormalizeSchurMassField.comp measurable_anchoredSchurConeField
  have hMain := map_schurFlagHaarCovarianceReciprocal_eq_simplex p d hL
  have hSimplex := map_ginibreSchurSimplexMarked_eq_anchored_normalized (k:=k+1) (l:=l) W 0
  have hDensity : ginibreSchurSimplexMarkedDensity (k:=k+1) (l:=l) W 0 =
      ginibreSchurSimplexDensity W := funext (ginibreSchurSimplexMarkedDensity_zero W)
  rw [hDensity] at hSimplex
  have hFrame : ginibrePositiveFrameConeLaw k l W 0 = Z • μ.map R :=
    ginibrePositiveFrameConeLaw_eq_tangent_map W (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl (by norm_num) (by unfold W; omega)
  change _ = (C*Z) • μ.map (F₀ ∘ R)
  rw [hMain]
  change C • ((volume : Measure (Fin l → HermitianMatrixCoordinates (k+1))).withDensity
    (ginibreSchurSimplexDensity W)).map ginibreSchurSimplexField = _
  rw [hSimplex, show (((Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure (k+1))).withDensity
      (ginibrePositiveFrameConeWeight W 0 ∘ anchoredConeField)).map F₀) =
      (ginibrePositiveFrameConeLaw k l W 0).map F₀ from rfl,
    hFrame, Measure.map_smul Z hF₀.aemeasurable, Measure.map_map hF₀ hR, smul_smul]

end NHBandPoisson
