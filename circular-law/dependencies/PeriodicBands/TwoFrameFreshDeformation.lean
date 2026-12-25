module

public import PeriodicBands.TwoFrameRectangle

/-! # D.23: exact fresh-square determinant factorization between two frames

The deformation uses only entries outside the tested rectangle. Both coordinate
restrictions are fixed before any tested entry is read.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def twoFrameOutsideDeformation {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (D : Matrix (Fin r) (Fin r) ℂ) (Zoff : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  L.conjTranspose * Zoff * Q + D

def twoFrameFreshDeformation {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (D : Matrix (Fin r) (Fin r) ℂ) (Zoff : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) : Matrix (Fin r) (Fin r) ℂ :=
  ((L.submatrix I id).conjTranspose)⁻¹ * twoFrameOutsideDeformation L Q D Zoff * (Q.submatrix J id)⁻¹

theorem two_frame_fresh_rectangle_factorization {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (D : Matrix (Fin r) (Fin r) ℂ) (Z : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m)
    (hL : IsUnit (L.submatrix I id)) (hQ : IsUnit (Q.submatrix J id)) :
    L.conjTranspose * Z * Q + D =
      (L.submatrix I id).conjTranspose *
        (Z.submatrix I J + twoFrameFreshDeformation L Q D (offTestedRectangle Z I J) I J) * Q.submatrix J id := by
  let A := (L.submatrix I id).conjTranspose
  let B := Q.submatrix J id
  let F := twoFrameOutsideDeformation L Q D (offTestedRectangle Z I J)
  have hDetL : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_conjTranspose, star_ne_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hL).ne_zero)
  have hDetQ : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hDetL
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hDetQ
  have hFactor : A * (Z.submatrix I J + A⁻¹ * F * B⁻¹) * B = A * Z.submatrix I J * B + F := by
    calc
      _ = A * Z.submatrix I J * B + (A * A⁻¹) * F * (B⁻¹ * B) := by noncomm_ring
      _ = _ := by rw [hAA, hBB, Matrix.one_mul, Matrix.mul_one]
  change L.conjTranspose * Z * Q + D = A * (Z.submatrix I J + A⁻¹ * F * B⁻¹) * B
  rw [hFactor, two_frame_tested_rectangle_split L Q Z I J]
  dsimp only [A, B, F, twoFrameOutsideDeformation]
  abel

theorem two_frame_fresh_rectangle_determinant_norm {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (D : Matrix (Fin r) (Fin r) ℂ) (Z : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m)
    (hL : IsUnit (L.submatrix I id)) (hQ : IsUnit (Q.submatrix J id)) :
    ‖(L.conjTranspose * Z * Q + D).det‖ = ‖(L.submatrix I id).det‖ *
      ‖(Z.submatrix I J + twoFrameFreshDeformation L Q D (offTestedRectangle Z I J) I J).det‖ *
        ‖(Q.submatrix J id).det‖ := by
  rw [two_frame_fresh_rectangle_factorization L Q D Z I J hL hQ, Matrix.det_mul, Matrix.det_mul,
    norm_mul, norm_mul, Matrix.det_conjTranspose, norm_star]

theorem offTestedRectangle_eq_of_outside_agreement {n m r : ℕ}
    (Z Z' : Matrix (Fin n) (Fin m) ℂ) (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m)
    (h : ∀ i j, ¬(i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J) → Z i j = Z' i j) :
    offTestedRectangle Z I J = offTestedRectangle Z' I J := by
  ext i j
  by_cases hij : i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J
  · simp only [offTestedRectangle, if_pos hij]
  · simp only [offTestedRectangle, if_neg hij, h i j hij]

theorem two_frame_fresh_deformation_ignores_tested_entries {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ) (D : Matrix (Fin r) (Fin r) ℂ)
    (Z Z' : Matrix (Fin n) (Fin m) ℂ) (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m)
    (h : ∀ i j, ¬(i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J) → Z i j = Z' i j) :
    twoFrameFreshDeformation L Q D (offTestedRectangle Z I J) I J =
      twoFrameFreshDeformation L Q D (offTestedRectangle Z' I J) I J := by
  rw [offTestedRectangle_eq_of_outside_agreement Z Z' I J h]

theorem two_frame_compression_graph_volume_le {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (hL : L.conjTranspose * L = 1) (hQ : Q.conjTranspose * Q = 1)
    (Z : Matrix (Fin n) (Fin m) ℂ) :
    graphLogVolume (L.conjTranspose * Z * Q) ≤ rectangularGraphLogVolume Z := by
  have hRight := rectangular_graph_volume_frame_compression (L.conjTranspose * Z) Q hQ
  have hLeft := rectangular_graph_volume_frame_compression Z.conjTranspose L hL
  have hStar : (L.conjTranspose * Z).conjTranspose = Z.conjTranspose * L := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← hStar, rectangularGraphLogVolume_conjTranspose, rectangularGraphLogVolume_conjTranspose] at hLeft
  rw [rectangularGraphLogVolume_square_eq] at hRight
  exact hRight.trans hLeft

theorem two_frame_outside_graph_budget {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (hL : L.conjTranspose * L = 1) (hQ : Q.conjTranspose * Q = 1)
    (D : Matrix (Fin r) (Fin r) ℂ) (Zoff : Matrix (Fin n) (Fin m) ℂ) :
    graphLogVolume (twoFrameOutsideDeformation L Q D Zoff) ≤
      graphLogVolume D + matrixFrobeniusSq Zoff / 2 + (r : ℝ) * Real.log 2 := by
  have hNoise := (two_frame_compression_graph_volume_le L Q hL hQ Zoff).trans
    (rectangular_graph_volume_energy_le Zoff)
  change graphLogVolume (L.conjTranspose * Zoff * Q) ≤ matrixFrobeniusSq Zoff / 2 at hNoise
  have hAdd := graphLogVolume_add_le (L.conjTranspose * Zoff * Q) D
  simp only [Fintype.card_fin] at hAdd
  unfold twoFrameOutsideDeformation
  exact hAdd.trans (by linarith)

theorem two_frame_fresh_deformation_graph_budget {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (hL : L.conjTranspose * L = 1) (hQ : Q.conjTranspose * Q = 1)
    (D : Matrix (Fin r) (Fin r) ℂ) (Zoff : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    graphLogVolume (twoFrameFreshDeformation L Q D Zoff I J) ≤ graphLogVolume D + matrixFrobeniusSq Zoff / 2 +
      graphLogVolume (L.submatrix I id)⁻¹ + graphLogVolume (Q.submatrix J id)⁻¹ + (r : ℝ) * Real.log 2 := by
  have hLeft := graphLogVolume_mul_le ((L.submatrix I id).conjTranspose)⁻¹ (twoFrameOutsideDeformation L Q D Zoff)
  have hRight := graphLogVolume_mul_le (((L.submatrix I id).conjTranspose)⁻¹ * twoFrameOutsideDeformation L Q D Zoff)
    (Q.submatrix J id)⁻¹
  have hAdjointCost : graphLogVolume ((L.submatrix I id).conjTranspose)⁻¹ =
      graphLogVolume (L.submatrix I id)⁻¹ := by
    rw [← Matrix.conjTranspose_nonsing_inv, graphLogVolume_conjTranspose]
  rw [hAdjointCost] at hLeft
  have hOutside := two_frame_outside_graph_budget L Q hL hQ D Zoff
  dsimp only [twoFrameFreshDeformation]
  linarith

end PeriodicBands
