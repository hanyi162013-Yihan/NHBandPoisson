module

public import NHBandPoisson.OpenPathFlatPrecisionRows
public import NHBandPoisson.OpenPathFlatBoundaryTilt

/-! A decaying geometric profile approximates the response of the
open precision inverse to a unit impulse at either endpoint. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openPathTwoFifthsBoundaryRoot : ℝ := Real.sqrt 63 - 8

def openPathTwoFifthsBoundaryVariance : ℝ := 180 / (45 + 4 * Real.sqrt 63)

theorem openPathTwoFifthsBoundaryVariance_pos : 0 < openPathTwoFifthsBoundaryVariance := by
  unfold openPathTwoFifthsBoundaryVariance
  positivity

theorem openPathTwoFifthsBoundaryRoot_abs_lt_one : |openPathTwoFifthsBoundaryRoot| < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)
  have hs := Real.sqrt_nonneg (63 : ℝ)
  unfold openPathTwoFifthsBoundaryRoot
  apply abs_lt.mpr
  constructor <;> nlinarith only [h, hs, sq_nonneg (Real.sqrt 63 - 7), sq_nonneg (Real.sqrt 63 - 8)]

theorem openPathTwoFifthsBoundaryRoot_quadratic :
    openPathTwoFifthsBoundaryRoot ^ 2 + 16 * openPathTwoFifthsBoundaryRoot + 1 = 0 := by
  unfold openPathTwoFifthsBoundaryRoot
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)]

private theorem openPathTwoFifthsBoundaryVariance_mul_diagonal :
    openPathTwoFifthsBoundaryVariance * (77 / 180 + (1 / 45) * openPathTwoFifthsBoundaryRoot) = 1 := by
  unfold openPathTwoFifthsBoundaryVariance openPathTwoFifthsBoundaryRoot
  have h : 0 < 45 + 4 * Real.sqrt (63 : ℝ) := by positivity
  field_simp [h.ne']
  ring

def openPathTwoFifthsBoundaryProfile (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  openPathTwoFifthsBoundaryVariance * openPathTwoFifthsBoundaryRoot ^ (i : ℕ)

def openPathTwoFifthsBoundaryProfileError (n : ℕ) : ℝ :=
  openPathTwoFifthsBoundaryVariance * openPathTwoFifthsBoundaryRoot ^ n *
    ((77 / 180) * openPathTwoFifthsBoundaryRoot + 1 / 45)

theorem openPathFlatPrecision_mulVec_twoFifthsBoundaryProfile (n : ℕ) :
    openPathFlatPrecision (2 / 5) (n + 1) *ᵥ openPathTwoFifthsBoundaryProfile n =
      Pi.single 0 (1 : ℝ) + openPathTwoFifthsBoundaryProfileError n • Pi.single (Fin.last (n + 1)) (1 : ℝ) := by
  let r := openPathTwoFifthsBoundaryRoot
  let v := openPathTwoFifthsBoundaryVariance
  let x := openPathTwoFifthsBoundaryProfile n
  have hRoot : r ^ 2 + 16 * r + 1 = 0 := openPathTwoFifthsBoundaryRoot_quadratic
  have hEnd : v * (77 / 180 + (1 / 45) * r) = 1 := openPathTwoFifthsBoundaryVariance_mul_diagonal
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [openPathFlatPrecision_mulVec_last_twoFifths]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne h0.symm,
      zero_add, mul_one, openPathTwoFifthsBoundaryProfile, Fin.val_last, Fin.val_castSucc,
      openPathTwoFifthsBoundaryProfileError, pow_succ]
    ring
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · have he : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = 0 := by
        apply Fin.ext
        simp
      rw [he, openPathFlatPrecision_mulVec_first_twoFifths]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne h0,
        mul_zero, add_zero, openPathTwoFifthsBoundaryProfile, Fin.val_succ, Fin.val_zero, pow_zero, zero_add, pow_one, mul_one]
      change (77 / 180) * v + (1 / 45) * (v * r) = 1
      linarith only [hEnd]
    · rw [← Fin.succ_castSucc, openPathFlatPrecision_mulVec_inner_twoFifths]
      have hLast : j.castSucc.succ ≠ Fin.last (n + 1) := by rw [Fin.succ_castSucc]; exact Fin.castSucc_ne_last _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero _),
        Pi.single_eq_of_ne hLast, mul_zero, add_zero, openPathTwoFifthsBoundaryProfile, Fin.val_succ,
        Fin.val_castSucc, pow_succ]
      change (16 / 45) * (v * (r ^ (j : ℕ) * r)) +
        (1 / 45) * (v * r ^ (j : ℕ) + v * (r ^ (j : ℕ) * r * r)) = 0
      rw [show (16 / 45) * (v * (r ^ (j : ℕ) * r)) +
        (1 / 45) * (v * r ^ (j : ℕ) + v * (r ^ (j : ℕ) * r * r)) =
          (v * r ^ (j : ℕ) / 45) * (r ^ 2 + 16 * r + 1) by ring, hRoot, mul_zero]

theorem tendsto_openPathTwoFifthsBoundaryProfileError_zero :
    Tendsto openPathTwoFifthsBoundaryProfileError atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one openPathTwoFifthsBoundaryRoot_abs_lt_one).const_mul
    openPathTwoFifthsBoundaryVariance
  have h' := h.mul_const ((77 / 180) * openPathTwoFifthsBoundaryRoot + 1 / 45)
  refine (show Tendsto (fun n ↦ openPathTwoFifthsBoundaryVariance * openPathTwoFifthsBoundaryRoot ^ n *
    ((77 / 180) * openPathTwoFifthsBoundaryRoot + 1 / 45)) atTop (𝓝 0) from
      by simpa only [mul_zero, zero_mul] using h').congr (fun _ ↦ rfl)

theorem openPathFlatPrecision_inv_mulVec_twoFifthsBoundary_eq (n : ℕ) :
    (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ *ᵥ (Pi.single 0 (1 : ℝ)) =
      openPathTwoFifthsBoundaryProfile n -
        openPathTwoFifthsBoundaryProfileError n •
          ((openPathFlatPrecision (2 / 5) (n + 1))⁻¹ *ᵥ (Pi.single (Fin.last (n + 1)) (1 : ℝ))) := by
  let H := openPathFlatPrecision (2 / 5) (n + 1)
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_openPathFlatPrecision (by norm_num) (by norm_num) (n + 1)).isUnit
  have h := congrArg (fun x ↦ H⁻¹ *ᵥ x) (openPathFlatPrecision_mulVec_twoFifthsBoundaryProfile n)
  change H⁻¹ *ᵥ (H *ᵥ openPathTwoFifthsBoundaryProfile n) =
    H⁻¹ *ᵥ (Pi.single 0 (1 : ℝ) +
      openPathTwoFifthsBoundaryProfileError n • Pi.single (Fin.last (n + 1)) (1 : ℝ)) at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul] at h
  exact eq_sub_of_add_eq h.symm

end NHBandPoisson
