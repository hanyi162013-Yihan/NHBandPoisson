module

public import NHBandPoisson.RevisedCoreEndDecay

/-! Reindex an evaluation target and extend the two active boundary
blocks to a full three-block window by zero on the unused coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {I I' J J' Ω : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    [DecidableEq J'] [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ} {ε B : ℝ}

def revisedCoreSelect (c : J ↪ J') : Matrix J J' ℂ :=
  (1 : Matrix J' J' ℂ).submatrix c id

def revisedCorePad (r : I' ↪ I) (c : J ↪ J') (A : Matrix I J ℂ) : Matrix I' J' ℂ :=
  A.submatrix r id * revisedCoreSelect c

omit [Fintype J] in
theorem revisedCoreSelect_apply (c : J ↪ J') (v : J' → ℂ) :
    revisedCoreSelect c *ᵥ v = v ∘ c :=
  funext fun i ↦ congrFun (Matrix.one_mulVec v) (c i)

omit [Fintype I] [Fintype I'] in
theorem revisedCorePad_apply [DecidableEq J] (r : I' ↪ I) (c : J ↪ J') (A : Matrix I J ℂ)
    (v : J' → ℂ) (i : I') :
    ((revisedCorePad r c A).toEuclideanLin (WithLp.toLp 2 v)) i =
      (A.toEuclideanLin (WithLp.toLp 2 (v ∘ c))) (r i) := by
  change ((A.submatrix r id * revisedCoreSelect c) *ᵥ v) i = (A *ᵥ (v ∘ c)) (r i)
  rw [← Matrix.mulVec_mulVec,revisedCoreSelect_apply]
  rfl

theorem revisedCorePad_mass (r : I' ↪ I) (c : J ↪ J') (A : Matrix I J ℂ) :
    matrixSquareMass (revisedCorePad r c A) ≤ matrixSquareMass A := by
  classical
  have hS : revisedCoreSelect c * (revisedCoreSelect c)ᴴ = 1 := by
    ext i j
    change ((1 : Matrix J' J' ℂ) * (1 : Matrix J' J' ℂ)ᴴ) (c i) (c j) = _
    simp [Matrix.one_apply,c.injective.eq_iff]
  have he : matrixSquareMass (revisedCorePad r c A) = matrixSquareMass (A.submatrix r id) := by
    rw [← revisedCore_trace_mass,← revisedCore_trace_mass,revisedCorePad,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc (revisedCoreSelect c),hS,Matrix.one_mul]
  rw [he]
  apply Finset.sum_le_sum
  intro j _
  change ∑ i, ‖A (r i) j‖^2 ≤ _
  rw [← Finset.sum_map Finset.univ r (fun i ↦ ‖A i j‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

theorem RevisedCoreEvaluation.pad {A : Ω → Matrix I J ℂ}
    (h : RevisedCoreEvaluation μ W A ε B) (r : I' ↪ I) (c : J ↪ J') :
    RevisedCoreEvaluation μ W (fun X ↦ revisedCorePad r c (A X)) ε B := by
  have hm : Measurable (fun X ↦ (A X).submatrix r id) :=
    Measurable.of_eval_matrix _ fun i j ↦ h.1.eval_matrix (i:=r i) (j:=j)
  refine ⟨measurable_matrixMul_complex hm measurable_const,le_trans (lintegral_mono ?_) h.2⟩
  intro x
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (revisedCorePad_mass r c (A x))) (Real.sqrt_nonneg _))

end NHBandPoisson
