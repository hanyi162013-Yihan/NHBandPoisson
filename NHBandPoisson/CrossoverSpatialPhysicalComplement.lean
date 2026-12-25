module

public import NHBandPoisson.GinibrePhysicalConeFrameReadout
public import NHBandPoisson.GinibrePhysicalFrameHeight
public import NHBandPoisson.GinibreCanonicalSchurFrame

/-! The anchored ring chart has an explicit orthonormal complement at
every physical frame, using the invertible first block as the pivot. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (J × F) F ℂ
local notation "N" => Matrix (J × F) (Fin ((k+1)*l)) ℂ

def crossoverSpatialPhysicalAmplitudeFrame (x : X) : A :=
  ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)

def crossoverSpatialPhysicalComplement (x : X) : N :=
  ginibreFrameComplement (ginibreRingFramePivotLayout l (k+1)) (crossoverSpatialPhysicalAmplitudeFrame x)

theorem measurable_crossoverSpatialPhysicalAmplitudeFrame :
    Measurable (crossoverSpatialPhysicalAmplitudeFrame (k:=k) (l:=l)) := by
  let unscaled (x : X) := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  have h : Measurable unscaled := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (continuous_apply j |>.comp ((continuous_apply i.2).comp continuous_id.matrix_conjTranspose)).measurable.comp
      (measurable_ginibreFramePhysicalPrefix i.1)
  exact (continuous_id.const_smul (ginibreRingFrameNormalScale l)).measurable.comp h

theorem measurable_crossoverSpatialPhysicalComplement :
    Measurable (crossoverSpatialPhysicalComplement (k:=k) (l:=l)) :=
  measurable_ginibreFrameComplement _ measurable_crossoverSpatialPhysicalAmplitudeFrame

theorem crossoverSpatialPhysicalAmplitudeFrame_gram (x : X) :
    (crossoverSpatialPhysicalAmplitudeFrame x)ᴴ * crossoverSpatialPhysicalAmplitudeFrame x = 1 := by
  let Q := crossoverSpatialPhysicalAmplitudeFrame x
  let H := ginibreFramePhysicalPrefix x
  let c := ginibreRingFrameNormalScale l
  let L := (((l+1:ℕ):ℝ):ℂ)
  have hScale : c * star c = L⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact ginibreRingFrameNormalScale_gram l
  have hBlock (i : J) : (ginibreRingBlockRows Q i)ᴴ*(ginibreRingBlockRows Q i) =
      L⁻¹ • ginibreFrameSiteMass H i := by
    change (c • (H i)ᴴ)ᴴ*(c • (H i)ᴴ) = L⁻¹ • (H i * (H i)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm (star c), hScale]
  calc
    Qᴴ*Q = ∑ i : J, (ginibreRingBlockRows Q i)ᴴ*(ginibreRingBlockRows Q i) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
        ginibreRingBlockRows, Matrix.submatrix_apply, id_eq]
      rw [Fintype.sum_prod_type]
    _ = L⁻¹ • (∑ i : J, ginibreFrameSiteMass H i) := by simp_rw [hBlock, Finset.smul_sum]
    _ = 1 := by
      rw [sum_ginibreFramePhysicalSiteMass, smul_smul]
      have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      have hEq : ((l+1:ℝ):ℂ) = L := by unfold L; push_cast; rfl
      rw [hEq, inv_mul_cancel₀ hL, one_smul]

theorem crossoverSpatialPhysicalComplement_grams (x : X) :
    let U := crossoverSpatialPhysicalComplement x
    let Q := crossoverSpatialPhysicalAmplitudeFrame x
    Uᴴ*U = 1 ∧ U*Uᴴ+Q*Qᴴ = 1 := by
  intro U Q
  let e := ginibreRingFramePivotLayout l (k+1)
  let c := ginibreRingFrameNormalScale l
  have hPivot : Qᴴ.submatrix id (e.symm ∘ Sum.inl) = star c • ginibreFramePhysicalPrefix x 0 := by
    ext a b
    simp only [e, Matrix.submatrix_apply, id_eq, Function.comp_apply, ginibreRingFramePivotLayout_symm_inl,
      Q, crossoverSpatialPhysicalAmplitudeFrame, Matrix.conjTranspose_smul, Matrix.smul_apply, c,
      Matrix.conjTranspose_apply, ginibreRingAmplitudeFrameFromHeights, star_star]
  have hPivotDet : IsUnit (Qᴴ.submatrix id (e.symm ∘ Sum.inl)).det := by
    rw [hPivot, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr ((star_ne_zero.mpr (ginibreRingFrameNormalScale_ne_zero l)) :
      star c ≠ 0)).pow _).mul (ginibreFramePhysicalPrefix_isUnit_det x 0)
  have hGram := ginibreFrameComplement_frameGram e Q (crossoverSpatialPhysicalAmplitudeFrame_gram x) hPivotDet
  have hFull : Matrix.fromCols Q U * (Matrix.fromCols Q U)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv e).mpr hGram
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows] at hFull
  exact ⟨ginibreFrameComplement_isometry e Q, by simpa only [add_comm] using hFull⟩

end NHBandPoisson
