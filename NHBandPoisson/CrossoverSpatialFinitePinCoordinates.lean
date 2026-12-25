module

public import NHBandPoisson.CrossoverSpatialConditionalPolarPin
public import NHBandPoisson.CrossoverSpatialHaarPinTransport
public import NHBandPoisson.SchurFlagSpatialMarkedPolar

/-! The source-shifted spatial Schur factors in microscopic coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l m p : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "R" => F ⊕ Fin m
local notation "M" => Matrix F F ℂ
local notation "P" => FlagLowerEntry (k+1) → ℂ
local notation "U" => ComplexUnitary F
local notation "W" => ((k+1)+p)

theorem schurFlagRingShiftedSpectralMatrices_microscopic (c : ℂ)
    (ξ : F → ℂ) (v : P) (a : J → ℂ) :
    schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral (fun i ↦ c*ξ i) (c • v))
      (fun i ↦ c*a i) = fun i ↦ c • (schurFlagUpperOfSpectral ξ v-a i • (1:M)) := by
  funext i
  unfold schurFlagRingShiftedSpectralMatrices
  rw [schurFlagUpperOfSpectral_scale,smul_sub,smul_smul]

set_option maxHeartbeats 4500000 in
theorem ginibreSpatialMeanCost_eq_ringCanonical (d : R ≃ Site W (l+1))
    (u : ComplexUnitary R) (a : J → M)
    (hG : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) :
    ginibreSpatialMeanCost (fun i ↦ schurFlagBlockProjection (fun r : R ↦ (d r).1) i)
      (schurFlagRingNormalizedProjection d) (schurFlagUnitaryColumns u) a =
      ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
        (ginibreRingCanonicalAmplitude d u) a := by
  let V := schurFlagUnitaryColumns u
  let Q := ginibreRingCanonicalAmplitude d u
  let B := ginibreRingFrameBlockRoot d u
  have hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d V i ∧
      ∀ j t, Q (i,j) t = B i j t := by
    intro i
    obtain ⟨hP,hSq⟩ := ginibreRingFrameBlockRoot_properties d u i (hG i)
    exact ⟨hP,hSq,fun _ _ ↦ rfl⟩
  have hSite (i : J) : Qᴴ * ginibreRingAmplitudeBlock i * Q = schurFlagRingBlockMass d V i := by
    rw [ginibreRingAmplitudeBlock_gram]
    have hSub : Q.submatrix (Prod.mk i) id = B i := by
      ext j t
      exact (hB i).2.2 j t
    rw [hSub,(hB i).1.isHermitian.eq,(hB i).2.1]
  have hMass (i : J) : Vᴴ * schurFlagBlockProjection (fun r : R ↦ (d r).1) i * V =
      schurFlagRingBlockMass d V i := by
    rw [schurFlagBlockProjection_eq_ringBlockRows]
    rfl
  have hCov (i : J) : flagConstraintCovariance (schurFlagRingNormalizedProjection d i) V =
      schurFlagRingBlockCovariance d V i := by
    unfold schurFlagRingNormalizedProjection schurFlagRingBlockCovariance schurFlagRingRawBlockCovariance
      schurFlagRingActiveProjection flagConstraintCovariance
    simp only [Matrix.mul_smul,Matrix.smul_mul]
  unfold ginibreSpatialMeanCost
  apply Finset.sum_congr rfl
  intro i _
  rw [hMass,hSite,hCov]
  change _ = ((a i)ᴴ * schurFlagRingBlockMass d V i * a i *
    (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q)⁻¹).trace.re
  rw [ginibreRingAmplitudeActive_gram_eq_blockCovariance d u Q B hB]

set_option maxHeartbeats 6500000 in
theorem schurFlagRingSpatialConstraintDensity_microscopic_eq_centered
    (d : R ≃ Site W (l+1)) (u : ComplexUnitary R) (ξ : F → ℂ) (v : P) (a : J → ℂ)
    (hG : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) (schurFlagRingPivots d (Nat.le_add_right (k+1) p)))
      (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let c := (((Real.sqrt ((l+1:ℝ)*((W:ℕ):ℝ)))⁻¹ : ℝ):ℂ)
    let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
    let σ := (6 * ((W:ℕ):ℝ≥0))⁻¹
    let Q := schurFlagUnitaryColumns u
    let G (i : J) := schurFlagRingBlockMass d Q i
    let T := schurFlagRingShiftedSpectralMatrices
      (schurFlagUpperOfSpectral (fun i ↦ c*ξ i) (c • v)) (fun i ↦ c*a i)
    schurFlagRingSpatialConstraintDensity d q σ Q T =
      schurFlagRingSpatialConstraintDensity d q σ Q 0 *
        ENNReal.ofReal (crossoverSpatialCanonicalGramGaussianPin W G (schurFlagUpperOfSpectral ξ v) a) := by
  intro c q σ Q G T
  have hW : 0 < W := by omega
  rw [schurFlagRingSpatialConstraintDensity_eq_zero_mul_exp_meanCost d q hW Q T hPivot]
  rw [ginibreSpatialMeanCost_eq_ringCanonical d u T hG]
  have hT : T = fun i ↦ c • (schurFlagUpperOfSpectral ξ v - a i • (1:M)) :=
    schurFlagRingShiftedSpectralMatrices_microscopic c ξ v a
  rw [hT]
  rfl

set_option maxHeartbeats 6500000 in
theorem crossoverSpatialCanonicalRawPolarPin_eq_microscopic (d : R ≃ Site W (l+1))
    (u : ComplexUnitary R) (ξ : F → ℂ) (v : P) (a : J → ℂ) (Y : J → M) (Z : J → U) :
    let c := (((Real.sqrt ((l+1:ℝ)*((W:ℕ):ℝ)))⁻¹ : ℝ):ℂ)
    let z (i : F) := c*ξ i
    let δ (i : J) := c*a i
    let G (i : J) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    let T := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z (c • v)) δ
    let Q := ginibreRingCanonicalAmplitude d u
    let V := ginibreRingCanonicalComplement d u
    let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
      Q V V T (Matrix.diagonal (fun i : J × F ↦ -δ i.1))
    let E (i : J) := Vᴴ * ginibreRingAmplitudeBlock i * V
    let B (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q V
    crossoverSpatialCanonicalRawPolarPin W G ξ (schurFlagUpperOfSpectral ξ v) a Y Z =
      ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) H z (fun i j ↦ z j - δ i)
        E B ginibreRingOrdinaryWeight p (fun i ↦ Y i * (Z i).val) (fun i ↦ (Z i).valᴴ) := by
  intro c z δ G T Q V H E B
  have hT : T = fun i ↦ c • (schurFlagUpperOfSpectral ξ v-a i • (1:M)) :=
    schurFlagRingShiftedSpectralMatrices_microscopic c ξ v a
  have hΔ : (fun i j ↦ z j - δ i) = fun i j ↦ c*(ξ j-a i) := by
    funext i j
    exact (mul_sub c (ξ j) (a i)).symm
  have hW : W-(k+1)=p := by omega
  unfold crossoverSpatialCanonicalRawPolarPin H
  dsimp only
  rw [hW,hΔ,hT]
  simp only [δ,c,z,E,B,neg_mul]
  rfl

theorem schurFlagRightBlockMassProfile_microscopic_eq_gram (d : R ≃ Site W (l+1))
    (u : ComplexUnitary R) {c : ℂ} (hc : c ≠ 0) (ξ : F → ℂ) (v : P) :
    schurFlagRightBlockMassProfile d u (fun i ↦ c*ξ i) (c • v) =
      crossoverSpatialCanonicalGramRightProfile
        (fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i) ξ v := by
  funext j i
  rw [schurFlagRightBlockMassProfile_microscopic_scale d u hc,
    schurFlagRightBlockMassProfile_eq_gram_quadratic]
  simp only [crossoverSpatialCanonicalGramRightProfile,Nat.cast_succ]

end NHBandPoisson
