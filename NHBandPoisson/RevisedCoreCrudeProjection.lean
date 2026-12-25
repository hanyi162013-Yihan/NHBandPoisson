module

public import NHBandPoisson.RevisedCoreOpenEvaluation

/-! The two boundary traces of a column of the evaluator are the
corresponding column of the projection onto the trace space. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

/-- Each column of the joint boundary projection has squared norm at
most one. The estimate also holds for Lean's zero inverse at singular Gram
matrices. -/
theorem revisedCore_boundary_projection (V : Fin 2 → M) (b : Fin 2) (j : J) :
    let P (a : Fin 2) := V a * ((revisedCoreGram V)⁻¹ * (V b)ᴴ)
    (∑ i, ‖P 0 i j‖^2) + (∑ i, ‖P 1 i j‖^2) ≤ 1 := by
  by_cases h : IsUnit (revisedCoreGram V).det
  · let A := (revisedCoreGram V)⁻¹ * (V b)ᴴ
    let P (a : Fin 2) := V a * A
    have hG : revisedCoreGram P = (P b)ᴴ := by
      unfold P
      rw [revisedCoreGram_mul,Matrix.mul_assoc]
      have hA : revisedCoreGram V * A = (V b)ᴴ := by
        unfold A
        rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,Matrix.one_mul]
      rw [hA,← Matrix.conjTranspose_mul]
    let S (a : Fin 2) := ∑ i, ‖P a i j‖^2
    have hS (a : Fin 2) : 0 ≤ S a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hDiag : S 0 + S 1 = ‖P b j j‖ := by
      have he := congrArg (fun T : M ↦ T j j) hG
      have he' : ((S 0+S 1:ℝ) : ℂ) = star (P b j j) := by
        simpa only [S,revisedCoreGram,Matrix.add_apply,revisedCore_diag_gram,
          Matrix.conjTranspose_apply,Complex.ofReal_add] using he
      simpa only [Complex.norm_real,Real.norm_of_nonneg (add_nonneg (hS 0) (hS 1)),
        norm_star] using congrArg norm he'
    have hSq : ‖P b j j‖^2 ≤ S b :=
      Finset.single_le_sum (f:=fun i ↦ ‖P b i j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hLe : S b ≤ S 0 + S 1 := by
      fin_cases b
      · exact le_add_of_nonneg_right (hS 1)
      · exact le_add_of_nonneg_left (hS 0)
    change S 0 + S 1 ≤ 1
    rw [hDiag]
    nlinarith only [hSq,hLe,hDiag,sq_nonneg (‖P b j j‖-1)]
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ h]

theorem revisedCore_boundary_entry (V : Fin 2 → M) (b a : Fin 2) (i j : J) :
    ‖(V a * ((revisedCoreGram V)⁻¹ * (V b)ᴴ)) i j‖ ≤ 1 := by
  let P (a : Fin 2) := V a * ((revisedCoreGram V)⁻¹ * (V b)ᴴ)
  let S (a : Fin 2) := ∑ k, ‖P a k j‖^2
  have hS (a : Fin 2) : 0 ≤ S a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖P a i j‖^2 ≤ S a :=
    Finset.single_le_sum (f:=fun k ↦ ‖P a k j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hLe : S a ≤ S 0 + S 1 := by
    fin_cases a
    · exact le_add_of_nonneg_right (hS 1)
    · exact le_add_of_nonneg_left (hS 0)
  have h1 := hsq.trans (hLe.trans (revisedCore_boundary_projection V b j))
  change ‖P a i j‖ ≤ 1
  nlinarith only [h1,sq_nonneg (‖P a i j‖-1)]

end NHBandPoisson
