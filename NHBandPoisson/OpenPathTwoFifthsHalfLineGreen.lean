module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryResponse
public import Mathlib.Data.Nat.Dist

/-! The half-line Green function for the flat open precision has a
translation invariant term and a correction reflected at the boundary. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def openPathTwoFifthsInteriorGreenCoefficient : ℝ := 45 / (2 * Real.sqrt 63)

def openPathTwoFifthsHalfLineGreen (i j : ℕ) : ℝ :=
  let r := openPathTwoFifthsBoundaryRoot
  let A := openPathTwoFifthsInteriorGreenCoefficient
  A * r ^ Nat.dist i j + (openPathTwoFifthsBoundaryVariance - A) * r ^ (i + j)

theorem openPathTwoFifthsHalfLineGreen_symm (i j : ℕ) :
    openPathTwoFifthsHalfLineGreen i j = openPathTwoFifthsHalfLineGreen j i := by
  unfold openPathTwoFifthsHalfLineGreen
  rw [Nat.dist_comm i j, Nat.add_comm i j]

theorem openPathTwoFifthsHalfLineGreen_zero_right (i : ℕ) :
    openPathTwoFifthsHalfLineGreen i 0 =
      openPathTwoFifthsBoundaryVariance * openPathTwoFifthsBoundaryRoot ^ i := by
  unfold openPathTwoFifthsHalfLineGreen
  rw [Nat.dist_eq_sub_of_le_right (Nat.zero_le i), Nat.sub_zero, Nat.add_zero]
  ring

private theorem openPathTwoFifthsInteriorGreenCoefficient_mul : openPathTwoFifthsInteriorGreenCoefficient *
    (16 + 2 * openPathTwoFifthsBoundaryRoot) = 45 := by
  unfold openPathTwoFifthsInteriorGreenCoefficient openPathTwoFifthsBoundaryRoot
  have h : 0 < Real.sqrt (63 : ℝ) := by positivity
  field_simp [h.ne']
  ring

private theorem openPathTwoFifthsBoundaryVariance_mul_end :
    openPathTwoFifthsBoundaryVariance * (77 + 4 * openPathTwoFifthsBoundaryRoot) = 180 := by
  unfold openPathTwoFifthsBoundaryVariance openPathTwoFifthsBoundaryRoot
  have h : 0 < 45 + 4 * Real.sqrt (63 : ℝ) := by positivity
  field_simp [h.ne']
  ring

theorem openPathTwoFifthsHalfLineGreen_boundary (j : ℕ) :
    (77 / 180) * openPathTwoFifthsHalfLineGreen 0 j +
      (1 / 45) * openPathTwoFifthsHalfLineGreen 1 j = (if j = 0 then 1 else 0) := by
  let r := openPathTwoFifthsBoundaryRoot
  let A := openPathTwoFifthsInteriorGreenCoefficient
  let v := openPathTwoFifthsBoundaryVariance
  have hv : v * (77 + 4 * r) = 180 := openPathTwoFifthsBoundaryVariance_mul_end
  have hA : A * (16 + 2 * r) = 45 := openPathTwoFifthsInteriorGreenCoefficient_mul
  have hr : r ^ 2 + 16 * r + 1 = 0 := openPathTwoFifthsBoundaryRoot_quadratic
  rcases j with _ | j
  · simp only [openPathTwoFifthsHalfLineGreen_zero_right, pow_zero, pow_one, mul_one, ite_true]
    change (77 / 180) * v + (1 / 45) * (v * r) = 1
    linarith only [hv]
  have h₀ : openPathTwoFifthsHalfLineGreen 0 (j + 1) = v * r ^ (j + 1) := by
    rw [openPathTwoFifthsHalfLineGreen_symm, openPathTwoFifthsHalfLineGreen_zero_right]
  have h₁ : openPathTwoFifthsHalfLineGreen 1 (j + 1) = A * r ^ j + (v - A) * r ^ (j + 2) := by
    unfold openPathTwoFifthsHalfLineGreen
    rw [Nat.dist_eq_sub_of_le (by omega : 1 ≤ j + 1)]
    rw [show j + 1 - 1 = j by omega, show 1 + (j + 1) = j + 2 by omega]
  rw [h₀, h₁, ite_eq_right (Nat.succ_ne_zero j), pow_succ r j, show r ^ (j + 2) = r ^ j * r ^ 2 by rw [pow_add]]
  have hRoot : 1 - r ^ 2 = -r * (16 + 2 * r) := by nlinarith only [hr]
  calc
    _ = r ^ j / 180 * (r * (v * (77 + 4 * r)) + 4 * A * (1 - r ^ 2)) := by ring
    _ = _ := by rw [hv, hRoot, show 4 * A * (-r * (16 + 2 * r)) = -4 * r * (A * (16 + 2 * r)) by ring, hA]; ring

theorem openPathTwoFifthsHalfLineGreen_interior (i j : ℕ) :
    (16 / 45) * openPathTwoFifthsHalfLineGreen (i + 1) j +
      (1 / 45) * (openPathTwoFifthsHalfLineGreen i j + openPathTwoFifthsHalfLineGreen (i + 2) j) =
      (if i + 1 = j then 1 else 0) := by
  let r := openPathTwoFifthsBoundaryRoot
  let A := openPathTwoFifthsInteriorGreenCoefficient
  let b := openPathTwoFifthsBoundaryVariance - A
  have hA : A * (16 + 2 * r) = 45 := openPathTwoFifthsInteriorGreenCoefficient_mul
  have hr : r ^ 2 + 16 * r + 1 = 0 := openPathTwoFifthsBoundaryRoot_quadratic
  have hHom (k : ℕ) : (16 / 45) * (b * r ^ (k + 1)) +
      (1 / 45) * (b * r ^ k + b * r ^ (k + 2)) = 0 := by
    rw [pow_succ r k, show r ^ (k + 2) = r ^ k * r ^ 2 by rw [pow_add]]
    linear_combination (b * r ^ k / 45) * hr
  have he (k : ℕ) :
      openPathTwoFifthsHalfLineGreen k j = A * r ^ Nat.dist k j + b * r ^ (k + j) := rfl
  rw [he, he, he, show i + 1 + j = i + j + 1 by omega, show i + 2 + j = i + j + 2 by omega]
  rw [show (16 / 45) * (A * r ^ Nat.dist (i + 1) j + b * r ^ (i + j + 1)) +
      (1 / 45) * ((A * r ^ Nat.dist i j + b * r ^ (i + j)) +
        (A * r ^ Nat.dist (i + 2) j + b * r ^ (i + j + 2))) =
      ((16 / 45) * (A * r ^ Nat.dist (i + 1) j) + (1 / 45) * (A * r ^ Nat.dist i j +
        A * r ^ Nat.dist (i + 2) j)) +
      ((16 / 45) * (b * r ^ (i + j + 1)) + (1 / 45) * (b * r ^ (i + j) + b * r ^ (i + j + 2))) by ring,
    hHom (i + j), add_zero]
  by_cases hi : j ≤ i
  · rw [ite_eq_right (by omega), Nat.dist_eq_sub_of_le_right hi,
      Nat.dist_eq_sub_of_le_right (by omega : j ≤ i + 1), Nat.dist_eq_sub_of_le_right (by omega : j ≤ i + 2),
      show i + 1 - j = i - j + 1 by omega, show i + 2 - j = i - j + 2 by omega,
      pow_succ r (i - j), show r ^ (i - j + 2) = r ^ (i - j) * r ^ 2 by rw [pow_add]]
    linear_combination (A * r ^ (i - j) / 45) * hr
  by_cases hj : i + 2 ≤ j
  · rw [ite_eq_right (by omega), Nat.dist_eq_sub_of_le hj, Nat.dist_eq_sub_of_le (by omega : i ≤ j),
      Nat.dist_eq_sub_of_le (by omega : i + 1 ≤ j),
      show j - i = j - (i + 2) + 2 by omega, show j - (i + 1) = j - (i + 2) + 1 by omega,
      pow_succ r (j - (i + 2)), show r ^ (j - (i + 2) + 2) = r ^ (j - (i + 2)) * r ^ 2 by rw [pow_add]]
    linear_combination (A * r ^ (j - (i + 2)) / 45) * hr
  have hj' : j = i + 1 := by omega
  subst j
  rw [ite_eq_left rfl, Nat.dist_eq_sub_of_le (by omega : i ≤ i + 1),
    Nat.dist_eq_sub_of_le_right (by omega : i + 1 ≤ i + 2), Nat.dist_self,
    show i + 1 - i = 1 by omega, show i + 2 - (i + 1) = 1 by omega, pow_zero, pow_one]
  linarith only [hA]

end NHBandPoisson
