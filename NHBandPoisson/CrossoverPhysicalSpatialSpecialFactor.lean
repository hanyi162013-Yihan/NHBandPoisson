module

public import NHBandPoisson.CrossoverPhysicalSpatialResidualModes
public import NHBandPoisson.GinibrePhysicalGradeModeEndpoint
public import NHBandPoisson.GinibreRingSpecialEdgeCompression

/-! The special factor for a spatial scalar potential has exactly the
same physical covariance and background as the unshifted factor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "P" => F × F
local notation "N" => J × P
local notation "A" => (P × Fin l) ⊕ P
local notation "V" => Matrix I F ℂ
local notation "U₀" => Matrix I (Fin ((k + 1) * l)) ℂ
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)

/-- The angular and radial special factor of the spatial duality matrix.
The ambient scalar potential is added back after conditioning the rows. -/
def ginibreRingSpatialSpecialRadialFactor (z : F → ℂ) (T : J → M) (a : J → ℂ) (ε : ℝ)
    (Q : V) (U : U₀) (R : J → M) (Y : J → ComplexUnitary F) : ℂ :=
  (ginibreFormalSpecialMatrix (RingHom.id ℂ)
    (ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U U T
      (Matrix.diagonal (fun i : I => -(ε : ℂ) * a i.1))) z
    (fun i => Uᴴ * ginibreRingAmplitudeBlock i * U)
    (fun i => flagComplementCovariance (ginibreRingAmplitudeActive i) Q U)
    (fun i => R i * (Y i).val) (fun i => (Y i).valᴴ)).det

theorem ginibreRingSpatialSource_eq_scalar_add_residual (Q : V) (s : ℂ)
    (z : F → ℂ) (B D : M) (a : J → ℂ) (ε : ℝ)
    (hz : Matrix.diagonal z = s • (1 : M) + (ε : ℂ) • D) :
    let T (i : J) := s • (1 : M) + (ε : ℂ) • (B - a i • 1)
    let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
      (1 : Matrix I I ℂ) 1 T (Matrix.diagonal (fun i : I => -(ε : ℂ) * a i.1))
    let G := (1 : Matrix (I × F) (I × F) ℂ) -
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (1 : M) ⊗ₖ (1 : M)
    ((1 : Matrix I I ℂ) ⊗ₖ Matrix.diagonal z - H ⊗ₖ (1 : M)).submatrix layout layout =
      s • G.submatrix layout layout + ginibreRingSpatialResidualBySite Q B D a ε := by
  intro T H G
  let E : J → Matrix I I ℂ := ginibreRingAmplitudeBlock
  let Λ : J → Matrix I I ℂ := ginibreRingAmplitudeActive
  let T₀ (i : J) := (ε : ℂ) • (B - a i • 1)
  let H₀ := ginibreSpatialProjectedFlagMean E Λ Q (1 : Matrix I I ℂ) 1 T₀ 0
  let S := Matrix.diagonal (fun i : I => (ε : ℂ) * a i.1)
  have hH : H = s • ginibreAmbientFlagMean E Λ Q (1 : M) + H₀ + S := by
    have hNeg : Matrix.diagonal (fun i : I => -(ε : ℂ) * a i.1) = -S := by
      simp [S, neg_mul, Matrix.diagonal_neg]
    unfold H H₀ T ginibreSpatialProjectedFlagMean ginibreAmbientFlagMean
    rw [hNeg, sub_neg_eq_add]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_zero, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum, T₀, E, Λ]
  have hShift :
      (((1 : Matrix I I ℂ) ⊗ₖ ((ε : ℂ) • D)) - S ⊗ₖ (1 : M)).submatrix layout layout =
      Matrix.of (fun i j : N => if i.1 = j.1 then
        ((1 : M) ⊗ₖ ((ε : ℂ) • (D - a i.1 • 1))) i.2 j.2 else 0) := by
    ext ⟨i,p,q⟩ ⟨j,r,t⟩
    simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, S]
    by_cases hij : i = j
    · subst j
      by_cases hpr : p = r
      · subst r
        simp [Matrix.smul_apply, smul_eq_mul, mul_sub, mul_assoc]
      · have hpair : (i, p) ≠ (i, r) := fun h => hpr (congrArg Prod.snd h)
        simp [hpair, hpr, Matrix.one_apply_ne]
    · have hpair : (i, p) ≠ (j, r) := fun h => hij (congrArg Prod.fst h)
      simp [hpair, hij, Matrix.one_apply_ne]
  rw [hz, hH, ginibreRingSpatialResidualBySite_eq_projectedMean]
  change _ = s • G.submatrix layout layout + (_ - (H₀ ⊗ₖ (1 : M)).submatrix layout layout)
  rw [← hShift]
  unfold G
  simp only [Matrix.kronecker_add, Matrix.add_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.one_kronecker_one, E, Λ]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 3200000 in
theorem det_ginibreRingSpatialSpecialRadialFactor_eq_site (hL : 3 ≤ l + 1)
    (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (hS : ∀ i, IsUnit (ginibreFrameSmoothedMass (finRotate (l + 1)) H i).det)
    {c : ℂ} (hc : c ≠ 0) (s : ℂ) (z : F → ℂ) (B D : M) (a : J → ℂ) (ε : ℝ)
    (hz : Matrix.diagonal z = s • (1 : M) + (ε : ℂ) • D)
    (U : U₀) (hU : Uᴴ * U = 1) (R : J → M) (Y : J → ComplexUnitary F) :
    let V₀ := c • ginibreRingAmplitudeFrameFromHeights H
    let Q := (U ⊗ₖ (1 : M)).submatrix layout id
    let g (i : J) := (H i)⁻¹ * H ((finRotate (l + 1)).symm i)
    let h (i : J) := (H i)⁻¹ * H (finRotate (l + 1) i)
    let B₀ := ginibreRingFlavorDiagonal (fun i => R i * (Y i).val)
    let Θ := ginibreRingThetaMatrix g h
    let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
    let D₀ := ginibreRingFlavoredFrameDifference H
    let M₀ := ginibreRingSpatialResidualBySite V₀ B D a ε
    ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M) + (ε : ℂ) • (B - a i • 1))
        a ε V₀ U R Y =
      (ginibreSpecialGradeSite B₀ Θ K D₀ M₀ s 1 Q).det := by
  intro V₀ Q g h B₀ Θ K D₀ M₀
  let E : J → Matrix I I ℂ := ginibreRingAmplitudeBlock
  let Λ : J → Matrix I I ℂ := ginibreRingAmplitudeActive
  let T (i : J) := s • (1 : M) + (ε : ℂ) • (B - a i • 1)
  let S := Matrix.diagonal (fun i : I => -(ε : ℂ) * a i.1)
  let H₀ := ginibreSpatialProjectedFlagMean E Λ V₀ (1 : Matrix I I ℂ) 1 T S
  have hMean : ginibreSpatialProjectedFlagMean E Λ V₀ U U T S = Uᴴ * H₀ * U := by
    simp only [H₀, ginibreSpatialProjectedFlagMean, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  unfold ginibreRingSpatialSpecialRadialFactor
  change (ginibreFormalSpecialMatrix _ (ginibreSpatialProjectedFlagMean E Λ V₀ U U T S) z _ _ _ _).det = _
  rw [hMean, det_ginibreFormalSpecialMatrix_of_ambientMean_eq_flavorCompression E Λ V₀ U H₀ z _ _ hU]
  let G := (1 : Matrix (I × F) (I × F) ℂ) -
    ginibreAmbientFlagMean E Λ V₀ (1 : M) ⊗ₖ (1 : M)
  let A₀ := ∑ i, E i ⊗ₖ (R i * (Y i).val)
  let C₀ := ∑ i, flagRowResidualCovariance (Λ i) V₀ ⊗ₖ (Y i).valᴴ
  let X₀ := (1 : Matrix I I ℂ) ⊗ₖ Matrix.diagonal z - H₀ ⊗ₖ (1 : M)
  have hA : A₀.submatrix layout layout = B₀ := ginibreRingAmplitudeFlavorDiagonal _
  have hC : C₀.submatrix layout layout = D₀ᴴ * K * D₀ :=
    ginibreRingFlavorConditionalCovariance_eq_edge hL H hH hS hc Y
  have hG : G.submatrix layout layout = Θ * D₀ :=
    ginibreRingScalarRegression_eq_flavored_theta_mul_difference hL H hH hS hc
  have hX : X₀.submatrix layout layout = s • (Θ * D₀) + M₀ :=
    (ginibreRingSpatialSource_eq_scalar_add_residual V₀ s z B D a ε hz).trans
      (congrArg (fun X => s • X + M₀) hG)
  change (Matrix.fromBlocks ((U ⊗ₖ (1 : M))ᴴ * A₀ * (U ⊗ₖ (1 : M)))
    ((U ⊗ₖ (1 : M))ᴴ * X₀ * (U ⊗ₖ (1 : M)))
    (-((U ⊗ₖ (1 : M))ᴴ * X₀ᴴ * (U ⊗ₖ (1 : M))))
    ((U ⊗ₖ (1 : M))ᴴ * C₀ * (U ⊗ₖ (1 : M)))).det = _
  have hCompress (X : Matrix (I × F) (I × F) ℂ) :
      (U ⊗ₖ (1 : M))ᴴ * X * (U ⊗ₖ (1 : M)) = Qᴴ * X.submatrix layout layout * Q := by
    simp only [Q, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [hCompress A₀, hCompress X₀, hCompress X₀ᴴ, hCompress C₀, ← Matrix.conjTranspose_submatrix,
    hA, hX, hC]
  have h := ginibreSpecialGradeSite_real_eq_siteCompressed B₀ Θ K D₀ M₀ s 1 Q
  rw [Complex.ofReal_one, one_smul] at h
  rw [h]
  simp only [ginibreSpecialSiteCompressed, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mul,
    one_smul, star_one, neg_one_smul]

theorem det_ginibrePhysicalSpatialGradeSite_one_eq_specialRadialFactor (hL : 3 ≤ l + 1)
    (s : ℂ) (z : F → ℂ) (x : GinibreHermitianComponent (k + 1) → RingIncrements (l + 1))
    (R : J → M) (Y : J → ComplexUnitary F) (B D : M) (a : J → ℂ) (ε : ℝ)
    (hz : Matrix.diagonal z = s • (1 : M) + (ε : ℂ) • D)
    (U : U₀) (hU : Uᴴ * U = 1)
    (hP : let V₀ := ginibreRingFrameNormalScale l •
        ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      U * Uᴴ + V₀ * V₀ᴴ = 1)
    (Q : Matrix A (P × Fin l) ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x) *
        ginibreCycleNormalColumns l) ∈ Matrix.unitaryGroup A ℂ) :
    let H := ginibreFramePhysicalPrefix x
    let V₀ := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let e := ginibreCycleModeToRingIndex l P
    let B₀ := (ginibreRingFlavorDiagonal (fun i => R i * (Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let D₀ := (ginibreRingFlavoredFrameDifference H).submatrix e e
    let M₀ := (ginibreRingSpatialResidualBySite V₀ B D a ε).submatrix e e
    (ginibreSpecialGradeSite B₀ Θ K D₀ M₀ s 1 Q).det =
      ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M) + (ε : ℂ) • (B - a i • 1)) a ε V₀ U R Y := by
  intro H V₀ g h e B₀ Θ K D₀ M₀
  have hMode := det_ginibrePhysicalGradeMode_of_source_real_eq_amplitude x R Y s
    (ginibreRingSpatialResidualBySite V₀ B D a ε) 1 U hU hP Q hQ
  simp only [Complex.ofReal_one] at hMode
  have hH := ginibreFramePhysicalPrefix_isUnit_det x
  exact hMode.trans (det_ginibreRingSpatialSpecialRadialFactor_eq_site hL H hH
    (isUnit_det_ginibreFrameSmoothedMass H hH) (ginibreRingFrameNormalScale_ne_zero l) s z B D a ε hz
    U hU R Y).symm

end NHBandPoisson
