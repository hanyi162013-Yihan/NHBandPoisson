module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryResponse

/-! The covariances of the two endpoint increments converge to a
diagonal matrix with an explicit common variance. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem openPathFlatPrecision_twoFifths_mulVec_rev (n : ℕ) (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    (openPathFlatPrecision (2 / 5) (n + 1) *ᵥ (fun j ↦ x j.rev)) i =
      (openPathFlatPrecision (2 / 5) (n + 1) *ᵥ x) i.rev := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.rev_last, openPathFlatPrecision_mulVec_last_twoFifths, openPathFlatPrecision_mulVec_first_twoFifths]
    simp only [Fin.rev_last, Fin.rev_castSucc]
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · have he : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = 0 := Fin.ext rfl
      rw [he, Fin.rev_zero, openPathFlatPrecision_mulVec_first_twoFifths, openPathFlatPrecision_mulVec_last_twoFifths]
      simp only [Fin.rev_zero, Fin.rev_succ]
    · rw [← Fin.succ_castSucc, openPathFlatPrecision_mulVec_inner_twoFifths]
      have he : (j.castSucc.succ).rev = j.rev.castSucc.succ := by
        rw [Fin.rev_succ, Fin.rev_castSucc, Fin.succ_castSucc]
      rw [he, openPathFlatPrecision_mulVec_inner_twoFifths]
      simp only [Fin.rev_castSucc, Fin.rev_succ]
      ring

theorem openPathFlatPrecision_inv_mulVec_single_last_twoFifths (n : ℕ) :
    (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ *ᵥ (Pi.single (Fin.last (n + 1)) (1 : ℝ)) =
      fun i ↦ (((openPathFlatPrecision (2 / 5) (n + 1))⁻¹ *ᵥ (Pi.single 0 (1 : ℝ))) i.rev) := by
  let H := openPathFlatPrecision (2 / 5) (n + 1)
  let e : Fin (n + 2) → ℝ := Pi.single 0 1
  let f : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) 1
  let u := H⁻¹ *ᵥ e
  let v (i : Fin (n + 2)) := u i.rev
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_openPathFlatPrecision (by norm_num) (by norm_num) (n + 1)).isUnit
  have hu : H *ᵥ u = e := by
    unfold u
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  have hv : H *ᵥ v = f := by
    funext i
    change (H *ᵥ (fun j ↦ u j.rev)) i = f i
    rw [openPathFlatPrecision_twoFifths_mulVec_rev, hu]
    unfold f e
    simp only [Pi.single_apply, Fin.rev_eq_iff, Fin.rev_zero]
  change H⁻¹ *ᵥ f = v
  rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec]

theorem openPathFlatPrecision_inv_twoFifths_boundary_diag_eq (n : ℕ) :
    (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ (Fin.last (n + 1)) (Fin.last (n + 1)) =
      (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ 0 0 := by
  have h := congrFun (openPathFlatPrecision_inv_mulVec_single_last_twoFifths n) (Fin.last (n + 1))
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Fin.rev_last] using h

theorem openPathFlatPrecision_inv_twoFifths_boundary_offDiag_eq (n : ℕ) :
    (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ 0 (Fin.last (n + 1)) =
      (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ (Fin.last (n + 1)) 0 := by
  have h := congrFun (openPathFlatPrecision_inv_mulVec_single_last_twoFifths n) 0
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Fin.rev_zero] using h

theorem tendsto_openPathFlatPrecision_inv_twoFifths_boundary_covariance :
    Tendsto (fun n : ℕ ↦ (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ 0 0)
      atTop (𝓝 openPathTwoFifthsBoundaryVariance) ∧
    Tendsto (fun n : ℕ ↦ (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ (Fin.last (n + 1)) 0)
      atTop (𝓝 0) := by
  let X (n : ℕ) := (openPathFlatPrecision (2 / 5) (n + 1))⁻¹
  let Y := openPathTwoFifthsBoundaryProfile
  let e := openPathTwoFifthsBoundaryProfileError
  obtain ⟨B, hB, hBound⟩ := exists_sum_abs_openPathFlatPrecision_inv_mulVec_le
    (by norm_num : (1 / 4 : ℝ) ≤ 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1 / 2)
  have hU (n : ℕ) (i : Fin (n + 2)) : |X n i (Fin.last (n + 1))| ≤ B := by
    let j := Fin.last (n + 1)
    let v : Fin (n + 2) → ℝ := Pi.single j 1
    have hv : (∑ i, |v i|) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro i _ hi
        simp [v, Pi.single_eq_of_ne hi]
      · simp
    have h := hBound (n + 1) v
    rw [hv, mul_one] at h
    have hi := Finset.single_le_sum (s := Finset.univ) (fun i _ ↦ abs_nonneg ((X n *ᵥ v) i)) (Finset.mem_univ i)
    have hEq : (X n *ᵥ v) i = X n i j := by
      unfold v
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hEq] at hi
    exact hi.trans h
  have hE (i : (n : ℕ) → Fin (n + 2)) :
      Tendsto (fun n ↦ e n * X n (i n) (Fin.last (n + 1))) atTop (𝓝 0) := by
    have h := ((continuous_abs.tendsto 0).comp tendsto_openPathTwoFifthsBoundaryProfileError_zero).mul_const B
    simp only [abs_zero, zero_mul, Function.comp_def] at h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hU n (i n)) (abs_nonneg _)
  have hEq (n : ℕ) (i : Fin (n + 2)) : X n i 0 = Y n i - e n * X n i (Fin.last (n + 1)) := by
    have h := congrFun (openPathFlatPrecision_inv_mulVec_twoFifthsBoundary_eq n) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  constructor
  · have h := (tendsto_const_nhds (x := openPathTwoFifthsBoundaryVariance)).sub (hE fun _ ↦ 0)
    rw [sub_zero] at h
    exact h.congr fun n ↦ by
      change _ = X n 0 0
      rw [hEq, show Y n 0 = openPathTwoFifthsBoundaryVariance by simp [Y, openPathTwoFifthsBoundaryProfile]]
  · have hP : Tendsto (fun n ↦ Y n (Fin.last (n + 1))) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one openPathTwoFifthsBoundaryRoot_abs_lt_one).comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id)).const_mul openPathTwoFifthsBoundaryVariance
      simp only [mul_zero] at h
      exact h.congr fun n ↦ rfl
    have h := hP.sub (hE fun n ↦ Fin.last (n + 1))
    rw [sub_zero] at h
    exact h.congr fun n ↦ (hEq n (Fin.last (n + 1))).symm

end NHBandPoisson
