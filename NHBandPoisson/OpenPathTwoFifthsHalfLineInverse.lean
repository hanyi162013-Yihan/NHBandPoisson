module

public import NHBandPoisson.OpenPathTwoFifthsHalfLineGreen
public import NHBandPoisson.OpenPathTwoFifthsBoundaryCovariance

/-! The restriction of the half-line Green function solves the finite
precision equation up to a source at the far endpoint. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openPathTwoFifthsHalfLineResidual (n j : ℕ) : ℝ :=
  (13 / 180) * openPathTwoFifthsHalfLineGreen (n + 1) j -
    (1 / 45) * openPathTwoFifthsHalfLineGreen (n + 2) j

theorem openPathFlatPrecision_mulVec_twoFifthsHalfLineGreen (n : ℕ) (j : Fin (n + 1)) :
    openPathFlatPrecision (2 / 5) (n + 1) *ᵥ (fun i ↦ openPathTwoFifthsHalfLineGreen (i : ℕ) (j : ℕ)) =
      Pi.single j.castSucc (1 : ℝ) + openPathTwoFifthsHalfLineResidual n (j : ℕ) •
        Pi.single (Fin.last (n + 1)) (1 : ℝ) := by
  let x (i : Fin (n + 2)) := openPathTwoFifthsHalfLineGreen (i : ℕ) (j : ℕ)
  let e := openPathTwoFifthsHalfLineResidual n (j : ℕ)
  have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · change (openPathFlatPrecision (2 / 5) (n + 1) *ᵥ x) (Fin.last (n + 1)) = _
    rw [openPathFlatPrecision_mulVec_last_twoFifths]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm, zero_add, mul_one]
    have h := openPathTwoFifthsHalfLineGreen_interior n (j : ℕ)
    rw [ite_eq_right (by omega : n + 1 ≠ (j : ℕ))] at h
    change (77 / 180) * openPathTwoFifthsHalfLineGreen (n + 1) (j : ℕ) +
      (1 / 45) * openPathTwoFifthsHalfLineGreen n (j : ℕ) = e
    unfold e openPathTwoFifthsHalfLineResidual
    linarith only [h]
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · have h0 : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = 0 := by apply Fin.ext; simp
      rw [h0, openPathFlatPrecision_mulVec_first_twoFifths]
      have he : (0 : Fin (n + 2)) = j.castSucc ↔ (j : ℕ) = 0 := by
        rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, eq_comm]
      have hLast : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := Fin.ne_of_val_ne (by simp)
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, he, hLast,
        ite_false, mul_zero, add_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add]
        using openPathTwoFifthsHalfLineGreen_boundary (j : ℕ)
    · rw [← Fin.succ_castSucc, openPathFlatPrecision_mulVec_inner_twoFifths]
      have hiLast : i.castSucc.succ ≠ Fin.last (n + 1) := by
        rw [Fin.succ_castSucc]
        exact Fin.castSucc_ne_last _
      have he : i.castSucc.succ = j.castSucc ↔ (i : ℕ) + 1 = (j : ℕ) := by
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hiLast, ite_false,
        mul_zero, add_zero, he, Fin.val_castSucc, Fin.val_succ] using
        openPathTwoFifthsHalfLineGreen_interior (i : ℕ) (j : ℕ)

theorem tendsto_openPathTwoFifthsHalfLineGreen_zero (j : ℕ) :
    Tendsto (fun i : ℕ ↦ openPathTwoFifthsHalfLineGreen i j) atTop (𝓝 0) := by
  let r := openPathTwoFifthsBoundaryRoot
  let A := openPathTwoFifthsInteriorGreenCoefficient
  let b := openPathTwoFifthsBoundaryVariance - A
  have hG : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one openPathTwoFifthsBoundaryRoot_abs_lt_one
  have hSub : Tendsto (fun i : ℕ ↦ i - j) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ (eventually_ge_atTop (k + j)).mono fun i hi ↦ ?_
    omega
  have hAdd : Tendsto (fun i : ℕ ↦ i + j) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_add_right i j) tendsto_id
  have h := ((hG.comp hSub).const_mul A).add ((hG.comp hAdd).const_mul b)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  change A * r ^ (i - j) + b * r ^ (i + j) = _
  unfold openPathTwoFifthsHalfLineGreen
  rw [Nat.dist_eq_sub_of_le_right hi]

theorem tendsto_openPathTwoFifthsHalfLineResidual_zero (j : ℕ) :
    Tendsto (fun n : ℕ ↦ openPathTwoFifthsHalfLineResidual n j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n 1) tendsto_id
  have h2 : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n 2) tendsto_id
  have h := (((tendsto_openPathTwoFifthsHalfLineGreen_zero j).comp h1).const_mul (13 / 180 : ℝ)).sub
    (((tendsto_openPathTwoFifthsHalfLineGreen_zero j).comp h2).const_mul (1 / 45 : ℝ))
  simpa only [openPathTwoFifthsHalfLineResidual, Function.comp_def, mul_zero, sub_self] using h

theorem openPathFlatPrecision_inv_twoFifthsHalfLineGreen_eq (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ i j.castSucc =
      openPathTwoFifthsHalfLineGreen (i : ℕ) (j : ℕ) - openPathTwoFifthsHalfLineResidual n (j : ℕ) *
        (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ i (Fin.last (n + 1)) := by
  let H := openPathFlatPrecision (2 / 5) (n + 1)
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_openPathFlatPrecision (by norm_num) (by norm_num) (n + 1)).isUnit
  have h := congrArg (fun x ↦ H⁻¹ *ᵥ x) (openPathFlatPrecision_mulVec_twoFifthsHalfLineGreen n j)
  change H⁻¹ *ᵥ (H *ᵥ (fun i ↦ openPathTwoFifthsHalfLineGreen (i : ℕ) (j : ℕ))) =
    H⁻¹ *ᵥ (Pi.single j.castSucc (1 : ℝ) +
      openPathTwoFifthsHalfLineResidual n (j : ℕ) • Pi.single (Fin.last (n + 1)) (1 : ℝ)) at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  have he := congrFun h i
  change _ = H⁻¹ i j.castSucc + openPathTwoFifthsHalfLineResidual n (j : ℕ) * H⁻¹ i (Fin.last (n + 1)) at he
  change H⁻¹ i j.castSucc = _
  linarith only [he]

end NHBandPoisson
