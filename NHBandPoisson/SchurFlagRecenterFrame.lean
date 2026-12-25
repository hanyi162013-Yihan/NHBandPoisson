module

public import NHBandPoisson.SchurFlagRecenter
public import NHBandPoisson.OrderedSchurBasis

/-! Re-centering a Schur chart at an arbitrary point of its affine frame. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k m : ℕ}
local notation "E" => SchurFlagChartCoordinates k m
local notation "R" => Fin k ⊕ Fin m

def schurFlagLocalTop (x : E) : Matrix (Fin k) (Fin k) ℂ :=
  1 + schurFlagLowerDirection k m x

theorem schurFlagLocalTop_transpose_upper (x : E) : (schurFlagLocalTop x)ᵀ.IsUpperTriangular := by
  intro i j h
  change j < i at h
  change (1 + schurFlagLowerDirection k m x) j i = 0
  rw [Matrix.add_apply,Matrix.one_apply_ne (ne_of_lt h),
    schurFlagLowerDirection_apply_of_le x (le_of_lt h),zero_add]

@[simp] theorem schurFlagLocalTop_diag (x : E) (i : Fin k) : schurFlagLocalTop x i i = 1 := by
  simp only [schurFlagLocalTop,Matrix.add_apply,Matrix.one_apply_eq,
    schurFlagLowerDirection_apply_of_le x le_rfl,add_zero]

@[simp] theorem det_schurFlagLocalTop (x : E) : (schurFlagLocalTop x).det = 1 := by
  rw [← Matrix.det_transpose,Matrix.det_of_isUpperTriangular (schurFlagLocalTop_transpose_upper x)]
  simp [Matrix.transpose_apply]

theorem schurFlagLocalTop_inv_transpose_upper (x : E) :
    ((schurFlagLocalTop x)⁻¹)ᵀ.IsUpperTriangular := by
  rw [Matrix.transpose_nonsing_inv]
  exact upperTriangular_nonsing_inv _ (schurFlagLocalTop_transpose_upper x)

theorem schurFlagLocalTop_inv_diag (x : E) (i : Fin k) : (schurFlagLocalTop x)⁻¹ i i = 1 := by
  have hs : IsUnit (schurFlagLocalTop x).det := by simp
  have h : ((schurFlagLocalTop x)⁻¹)ᵀ * (schurFlagLocalTop x)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ hs,Matrix.transpose_one]
  have he := congrArg (fun T : Matrix (Fin k) (Fin k) ℂ ↦ T i i) h
  rw [upperTriangular_mul_apply_diag _ _ (schurFlagLocalTop_inv_transpose_upper x)
    (schurFlagLocalTop_transpose_upper x)] at he
  simpa only [Matrix.transpose_apply,schurFlagLocalTop_diag,mul_one,Matrix.one_apply_eq] using he

/-- Completion of a normalized rectangular frame to a unit-determinant
change of coordinates in the original adapted frame. -/
def schurFlagChangeFrame (x : E) : Matrix R R ℂ :=
  Matrix.fromBlocks (schurFlagLocalTop x) 0 (schurFlagComplementDirection k m x) 1

@[simp] theorem det_schurFlagChangeFrame (x : E) : (schurFlagChangeFrame x).det = 1 := by
  rw [schurFlagChangeFrame, Matrix.det_fromBlocks_zero₁₂, det_schurFlagLocalTop,Matrix.det_one,mul_one]

def schurFlagRecenter (x : E) : E →ₗ[ℂ] E :=
  schurFlagRecenterAction (schurFlagLocalTop x)⁻¹ (schurFlagComplementDirection k m x)

@[simp] theorem det_schurFlagRecenter (x : E) : LinearMap.det (schurFlagRecenter x) = 1 :=
  det_schurFlagRecenterAction _ _ (schurFlagLocalTop_inv_transpose_upper x)
    (schurFlagLocalTop_inv_diag x)

theorem schurFlagChangeFrame_mul_localFrame_recenter (x u : E) :
    schurFlagChangeFrame x * schurFlagLocalFrame (schurFlagRecenter x u) =
      schurFlagLocalFrame (x + u) := by
  let T := schurFlagLocalTop x
  let B := schurFlagLowerDirection k m
  let Y := schurFlagComplementDirection k m
  have hT : IsUnit T.det := by simp [T]
  have hL := schurFlagRecenterAction_lower T⁻¹ (Y x)
    (schurFlagLocalTop_inv_transpose_upper x) u
  have hY := schurFlagRecenterAction_complement T⁻¹ (Y x) u
  change Matrix.fromBlocks T 0 (Y x) 1 *
      Matrix.fromRows (1 + B (schurFlagRecenter x u)) (Y (schurFlagRecenter x u)) =
    Matrix.fromRows (1 + B (x + u)) (Y (x + u))
  rw [show B (schurFlagRecenter x u) = T⁻¹ * B u from hL,
    show Y (schurFlagRecenter x u) = Y u - Y x * (T⁻¹ * B u) from hY,
    Matrix.fromBlocks_mul_fromRows,Matrix.zero_mul,add_zero,Matrix.one_mul,
    map_add,map_add]
  congr 1
  · rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hT,Matrix.one_mul]
    change 1 + B x + B u = 1 + (B x + B u)
    exact add_assoc _ _ _
  · rw [Matrix.mul_add,Matrix.mul_one]
    abel

theorem schurFlagUpperDirection_add_recenter (x u : E) :
    schurFlagUpperDirection k m (x + u) =
      schurFlagUpperDirection k m x + schurFlagUpperDirection k m (schurFlagRecenter x u) := by
  rw [map_add]
  exact congrArg _ (schurFlagRecenterAction_upper _ _ (schurFlagLocalTop_inv_transpose_upper x) u).symm

end NHBandPoisson
