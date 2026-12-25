module

public import NHBandPoisson.SchurFlagRingPolarFactors
public import NHBandPoisson.GinibreRedistributedPolarIntegral
public import NHBandPoisson.GinibreOrdinarySchurComplement
public import NHBandPoisson.SchurFlagRingSpecialBound

/-! The actual ring conditional determinant with the separation of radii and angles used in Section 11.2. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {l k n m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin k ⊕ Fin m
local notation "I" => J × Fin k
local notation "P" => Fin (k*l)
local notation "F" => Fin k
local notation "A" => Matrix P P ℂ
local notation "M" => Matrix F F ℂ

/-- The conditional determinant moment is exactly the iterated radial and angular
integral after the formal upper and lower arguments have been redistributed. -/
theorem coe_toReal_schurFlagHaarDetMoment_eq_redistributedFactors_withFrame
    (d : R ≃ Site (k+n) (l+1))
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < k+n) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    ∃ Q : Matrix I F ℂ, ∃ U : Matrix I P ℂ, ∃ B₀ : J → M,
    Uᴴ*U=1 ∧
    (∀ i, (B₀ i).PosDef ∧ B₀ i*B₀ i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B₀ i a b) ∧
    ∀ (z : F → ℂ) (v : FlagLowerEntry k → ℂ),
      let W : ℝ≥0 := ((k+n : ℕ) : ℝ≥0)
      let E (i : J) : A := Uᴴ * ginibreRingAmplitudeBlock i * U
      let B (i : J) : A := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
      let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U
        (schurFlagUpperOfSpectral z v)
      let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
      let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q (6*W)⁻¹ u z v).toReal : ℂ) =
        ∫ X : J → M, ∫ Y : J → ComplexUnitary F,
          ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B ginibreRingOrdinaryWeight n
            (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ) ∂μ ∂ν := by
  obtain ⟨Q,U,B₀,hFrame,hB₀,hFactors⟩ :=
    det_schurFlagRingGinibreDualityMatrix_ordinarySpecial_withFrame d u hMass
  have hU : Uᴴ*U=1 := by
    ext a b
    have h := congrFun (congrFun hFrame (Sum.inr a)) (Sum.inr b)
    simpa only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,
      Sum.inr.injEq] using h
  refine ⟨Q,U,B₀,hU,hB₀,?_⟩
  intro z v W E B D ν μ
  have hw : (0:ℝ≥0) < W := by
    change (0:ℝ≥0) < ((k+n:ℕ):ℝ≥0)
    exact_mod_cast hW
  rw [coe_toReal_schurFlagHaarDetMoment_eq_ginibreDuality d q hW u z v hV]
  simp_rw [hFactors,ginibreProjectedFlagDualMatrix]
  exact integral_ginibreFactoredGaussian_eq_redistributed W hw D z E B ginibreRingOrdinaryWeight n

theorem coe_toReal_schurFlagHaarDetMoment_eq_redistributedFactors
    (d : R ≃ Site (k+n) (l+1))
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < k+n) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    ∃ Q : Matrix I F ℂ, ∃ U : Matrix I P ℂ, ∀ (z : F → ℂ) (v : FlagLowerEntry k → ℂ),
      let W : ℝ≥0 := ((k+n : ℕ) : ℝ≥0)
      let E (i : J) : A := Uᴴ * ginibreRingAmplitudeBlock i * U
      let B (i : J) : A := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
      let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U
        (schurFlagUpperOfSpectral z v)
      let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
      let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q (6*W)⁻¹ u z v).toReal : ℂ) =
        ∫ X : J → M, ∫ Y : J → ComplexUnitary F,
          ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B ginibreRingOrdinaryWeight n
            (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ) ∂μ ∂ν := by
  obtain ⟨Q,U,_B₀,_hU,_hB₀,hIntegral⟩ :=
    coe_toReal_schurFlagHaarDetMoment_eq_redistributedFactors_withFrame d q hW u hMass hV
  exact ⟨Q,U,hIntegral⟩

theorem det_ginibreFormalOrdinaryMatrix_redistributed (z : F → ℂ) (w : J → ℂ) (i : J)
    (X : J → M) (Y : J → ComplexUnitary F)
    (h : IsUnit (∑ j : J, w j • (Y j).valᴴ).det) :
    let Ψ := ∑ j : J, w j • (Y j).valᴴ
    let Z := Matrix.diagonal z
    (ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z w i
        (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ)).det =
      (Ψ*(Y i).val).det * (X i+Z*Ψ⁻¹*Zᴴ*(Y i).valᴴ).det := by
  intro Ψ Z
  have hM :
      ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z w i
          (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ) =
        Matrix.fromBlocks Z (-(X i*(Y i).val)) Ψ Zᴴ := by
    ext (a|a) (b|b) <;>
      simp [ginibreFormalOrdinaryMatrix,Ψ,Z,Matrix.sum_apply,Matrix.smul_apply,
        Matrix.diagonal_conjTranspose]
    rfl
  rw [hM]
  exact det_ginibreOrdinarySchurComplement Z (X i) Ψ (Y i) h

end NHBandPoisson
