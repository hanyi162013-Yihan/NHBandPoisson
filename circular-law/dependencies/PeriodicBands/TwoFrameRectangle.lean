module
public import PeriodicBands.OffSquareDecomposition
public import PeriodicBands.MaximumFrameChart
public import PeriodicBands.RectangularGraphSingularLog
public import PeriodicBands.KernelWhiteningGram

/-! # Exact isolation of the fresh rectangle between two fixed frames -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def offTestedRectangle {α : Type*} [Zero α] {n m r : ℕ} (Z : Matrix (Fin n) (Fin m) α)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) : Matrix (Fin n) (Fin m) α :=
  fun i j => if i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J then 0 else Z i j

theorem offTestedRectangle_selected_zero {n m r : ℕ} (Z : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) (i j : Fin r) :
    offTestedRectangle Z I J (I i) (J j) = 0 := by
  simp [offTestedRectangle, testedColumnSupport]

theorem offTestedRectangle_energy_le {n m r : ℕ} (Z : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    matrixFrobeniusSq (offTestedRectangle Z I J) ≤ matrixFrobeniusSq Z := by
  unfold matrixFrobeniusSq
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J
  · simp only [offTestedRectangle, if_pos h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · simpa only [offTestedRectangle, if_neg h] using! (le_refl (‖Z i j‖ ^ 2))

theorem two_frame_selected_rectangle_sum {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (Z : Matrix (Fin n) (Fin m) ℂ) (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) (a b : Fin r) :
    ((L.submatrix I id).conjTranspose * Z.submatrix I J * Q.submatrix J id) a b =
      ∑ j ∈ testedColumnSupport J, ∑ i ∈ testedColumnSupport I, star (L i a) * Z i j * Q j b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Finset.sum_mul,
    testedColumnSupport]
  rw [Finset.sum_image (by intro a _ b _ h; exact J.injective h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_image (by intro a _ b _ h; exact I.injective h)]

theorem two_frame_tested_rectangle_split {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (Z : Matrix (Fin n) (Fin m) ℂ) (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    L.conjTranspose * Z * Q = L.conjTranspose * offTestedRectangle Z I J * Q +
      (L.submatrix I id).conjTranspose * Z.submatrix I J * Q.submatrix J id := by
  ext a b
  have hTerm (i : Fin n) (j : Fin m) : star (L i a) * Z i j * Q j b =
      star (L i a) * offTestedRectangle Z I J i j * Q j b +
        (if i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J then star (L i a) * Z i j * Q j b else 0) := by
    by_cases hi : i ∈ testedColumnSupport I <;> by_cases hj : j ∈ testedColumnSupport J <;>
      simp [offTestedRectangle, hi, hj]
  have hInner (j : Fin m) : (∑ i : Fin n,
      if i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J then star (L i a) * Z i j * Q j b else 0) =
      if j ∈ testedColumnSupport J then ∑ i ∈ testedColumnSupport I, star (L i a) * Z i j * Q j b else 0 := by
    by_cases hj : j ∈ testedColumnSupport J <;> simp [hj]
  rw [Matrix.add_apply, two_frame_selected_rectangle_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  calc
    _ = ∑ j : Fin m, ∑ i : Fin n,
        (star (L i a) * offTestedRectangle Z I J i j * Q j b +
          if i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J then star (L i a) * Z i j * Q j b else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl (fun i _ => hTerm i j)
    _ = _ := by simp only [Finset.sum_add_distrib, hInner]; simp

end PeriodicBands
