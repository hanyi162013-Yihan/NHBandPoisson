module

public import NHBandPoisson.CrossoverPhysicalSpatialPinnedSource
public import NHBandPoisson.GinibreRingFrameSiteRows
public import NHBandPoisson.CrossoverSpatialPinEnergy
public import NHBandPoisson.CrossoverArcCompactResidualBound
public import NHBandPoisson.GinibreFrameTensorNormalization

/-! The spatial lifted residual and pin action can be computed with
the unnormalized height frame. The common normalizing scale cancels
before applying norm bounds on the site matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "M" => Matrix F F ℂ
local notation "L" => Matrix P P ℂ
local notation "V" => Matrix (J × F) F ℂ

private theorem crossoverPinnedSourceEntry_smul_gram (G : J → M)
    (D B : M) (a : J → ℂ) (i e : J) (c : ℂˣ)
    (hS : IsUnit (∑ j, ginibreRingOrdinaryWeight i j • G j : M).det) :
    crossoverPinnedSourceEntry ginibreRingOrdinaryWeight (fun j => c • G j) D B a i e =
      crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D B a i e := by
  let S : M := ∑ j, ginibreRingOrdinaryWeight i j • G j
  have hSum : (∑ j, ginibreRingOrdinaryWeight i j • (c • G j) : M) = c • S := by
    unfold S
    simp only [Units.smul_def, smul_comm (ginibreRingOrdinaryWeight i _), Finset.smul_sum]
  unfold crossoverPinnedSourceEntry
  simp only [hSum]
  rw [Matrix.inv_smul' _ c hS]
  have hTerm (j : J) :
      (B - a i • (1 : M)) * (c⁻¹ • S⁻¹) * (c • G j) =
      (B - a i • (1 : M)) * S⁻¹ * G j := by
    simp only [Units.smul_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  simp only [hTerm, S]

private theorem crossoverArcLiftedSourceResidual_smul_frame (G : J → M)
    (D B : M) (a : J → ℂ) (T : J → L) (ε : ℝ) (c d : ℂˣ)
    (hS : ∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • G j : M).det)
    (hT : ∀ i, IsUnit (T i).det) :
    crossoverArcLiftedSourceResidual (fun j => d • G j) D B a
      (fun j => c • T j) (fun j => (c • T j)⁻¹) ε =
    crossoverArcLiftedSourceResidual G D B a T (fun j => (T j)⁻¹) ε := by
  ext ⟨i,p⟩ ⟨e,q⟩
  change (ε : ℂ) * ((c • T i) * crossoverPinnedSourceEntry ginibreRingOrdinaryWeight
      (fun j => d • G j) D B a i e * (c • T e)⁻¹) p q =
    (ε : ℂ) * (T i * crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D B a i e * (T e)⁻¹) p q
  rw [crossoverPinnedSourceEntry_smul_gram G D B a i e d (hS i), Matrix.inv_smul' _ c (hT e)]
  simp only [Units.smul_def, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_smul_frame
    (Q : V) (B D : M) (a : J → ℂ) (ε : ℝ) {c : ℂ} (hc : c ≠ 0) :
    let T (i : J) := ginibreRingBlockRows Q i ⊗ₖ (1 : M)
    let F₀ (i : J) := (ginibreRingBlockRows Q i)ᴴ * ginibreRingBlockRows Q i
    (∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i, IsUnit (T i).det) →
    ginibreRingSpatialResidualBySite (c • Q) B D a ε * ginibreRingCutAmplitudeTransfer (c • Q) =
      ginibreRingSpatialResidualBySite Q B D a ε * ginibreRingCutAmplitudeTransfer Q := by
  intro T F₀ hS hT
  let u : ℂˣ := Units.mk0 c hc
  let d : ℂˣ := Units.mk0 (star c * c) (mul_ne_zero (star_ne_zero.mpr hc) hc)
  have hBlock (i : J) : ginibreRingBlockRows (c • Q) i = c • ginibreRingBlockRows Q i := rfl
  have hT₁ (i : J) : ginibreRingBlockRows (c • Q) i ⊗ₖ (1 : M) = u • T i := by
    change _ = c • T i
    rw [hBlock, Matrix.smul_kronecker]
  have hF₁ (i : J) : (ginibreRingBlockRows (c • Q) i)ᴴ * ginibreRingBlockRows (c • Q) i = d • F₀ i := by
    change _ = (star c * c) • F₀ i
    rw [hBlock, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource,
    ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource]
  dsimp only
  simp only [hT₁, hF₁]
  exact crossoverArcLiftedSourceResidual_smul_frame F₀ D B a T ε u d hS hT

theorem ginibreSpatialMeanCost_smul_frame {I J₀ : Type*} [Fintype I] [Fintype J₀] [DecidableEq I]
    (E Λ : J₀ → Matrix I I ℂ) (Q : Matrix I F ℂ) (B : J₀ → M) {c : ℂ} (hc : c ≠ 0)
    (hCov : ∀ i, IsUnit (flagConstraintCovariance (Λ i) Q).det) :
    ginibreSpatialMeanCost E Λ (c • Q) B = ginibreSpatialMeanCost E Λ Q B := by
  let d : ℂˣ := Units.mk0 (star c * c) (mul_ne_zero (star_ne_zero.mpr hc) hc)
  have hGram (A : Matrix I I ℂ) : (c • Q)ᴴ * A * (c • Q) = d • (Qᴴ * A * Q) := by
    change _ = (star c * c) • (Qᴴ * A * Q)
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm c (star c)]
  have hCov₀ (i : J₀) : flagConstraintCovariance (Λ i) (c • Q) =
      d • flagConstraintCovariance (Λ i) Q := hGram (Λ i)
  unfold ginibreSpatialMeanCost
  apply Finset.sum_congr rfl
  intro i _
  rw [hGram, hCov₀, Matrix.inv_smul' _ d (hCov i)]
  simp only [Units.smul_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

set_option maxHeartbeats 3100000 in
theorem ginibreComplexFrobeniusSq_ginibreRingSpatialLiftedResidual_sub_le_of_heightFrame
    (x : GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)) (B D : M) (a : J → ℂ)
    {W U K : ℝ} (hW : 0 < W) (hU : 0 ≤ U) (ha : ∀ i, ‖a i‖ ≤ K) :
    let H := ginibreFramePhysicalPrefix x
    let Q₀ := ginibreRingAmplitudeFrameFromHeights H
    let Q := ginibreRingFrameNormalScale l • Q₀
    let F₀ (i : J) := (ginibreRingBlockRows Q₀ i)ᴴ * ginibreRingBlockRows Q₀ i
    let T (i : J) := ginibreRingBlockRows Q₀ i ⊗ₖ (1 : M)
    (∀ i, ‖F₀ i‖ ≤ U) →
    (∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i, ‖(∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖ ≤ U) →
    (∀ i, ‖T i‖ ≤ U) → (∀ i, ‖(T i)⁻¹‖ ≤ U) →
    let ε := (Real.sqrt ((l + 1 : ℝ) * W))⁻¹
    let Z (b : J → ℂ) := ginibreRingSpatialResidualBySite Q B D b ε * ginibreRingCutAmplitudeTransfer Q
    ginibreComplexFrobeniusSq (Z a - Z 0) ≤
      4 * (k + 1 : ℝ) ^ 4 * (U ^ 2 * K * (1 + U ^ 2)) ^ 2 / W := by
  intro H Q₀ Q F₀ T hF hS hSi hT hTi ε Z
  have hTá (i : J) : IsUnit (T i).det := by
    have hi := ((ginibreFramePhysicalPrefix_isUnit_det x) i).star
    rw [← Matrix.det_conjTranspose] at hi
    exact (ginibreKronecker_one_det_inv (H i)ᴴ hi).1
  have hLift (b : J → ℂ) : Z b = crossoverArcLiftedSourceResidual F₀ D B b T (fun i => (T i)⁻¹) ε :=
    (ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_smul_frame Q₀ B D b ε
      (ginibreRingFrameNormalScale_ne_zero l) hS hTá).trans
      (ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource Q₀ B D b ε)
  rw [hLift a, hLift 0]
  have h := ginibreComplexFrobeniusSq_crossoverArcLiftedSourceResidual_sub_le (l := l) (k := k + 1)
    (W := W) (C := U ^ 2 * K * (1 + U ^ 2)) F₀ D B a T (fun i => (T i)⁻¹) hW hS
    (fun i e p q => norm_crossoverArcCompactResidual_entry_le (l := l) (k := k + 1)
      F₀ D B a T (fun i => (T i)⁻¹) i e p q hU hF (hSi i) (ha i) (hT i) (hTi e))
  simpa only [ε, Nat.cast_succ] using h

end NHBandPoisson
