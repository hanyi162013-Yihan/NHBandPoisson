module

public import PeriodicBands.UniformOriginalDysonRows
public import EllipticLaw.Appendix.LargeHeightReciprocalDyson

/-! # Actual independent-reference matrix Dyson residual and large-height limit

All row, covariance and integrability estimates are discharged. The profile
may be any nonnegative doubly stochastic matrix, without symmetry.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem independent_covariance_vertex_upper (S : Matrix ι ι ℝ)
    (G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (i : ι) (b : Fin 2) :
    (independentProfileCovariance S (fun j => vertexBlock G j j) i * vertexBlock G i i) 0 b =
      ∑ j, (S i j : ℂ) * (G (Sum.inr j) (Sum.inr j) * G (Sum.inl i) (vertexIndex i b)) := by
  fin_cases b <;> simp [independentProfileCovariance, vertexBlock, vertexIndex,
    Matrix.mul_apply, Fin.sum_univ_two, Finset.sum_mul, mul_assoc]

theorem independent_covariance_vertex_lower (S : Matrix ι ι ℝ)
    (G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (i : ι) (b : Fin 2) :
    (independentProfileCovariance S (fun j => vertexBlock G j j) i * vertexBlock G i i) 1 b =
      ∑ j, (S j i : ℂ) * (G (Sum.inl j) (Sum.inl j) * G (Sum.inr i) (vertexIndex i b)) := by
  fin_cases b <;> simp [independentProfileCovariance, vertexBlock, vertexIndex,
    Matrix.mul_apply, Fin.sum_univ_two, Finset.sum_mul, mul_assoc]

theorem uniform_original_vertexBlock_norm_le (S : Matrix ι ι ℝ) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : ι) :
    ‖vertexBlock (expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S (Matrix.scalar ι z) ξ) i i‖ ≤
      2 / ξ.im := by
  have h := finTwoMatrix_norm_le_of_entries
    (vertexBlock (expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S (Matrix.scalar ι z) ξ) i i)
    (by positivity : 0 ≤ 1 / ξ.im) (fun a b =>
      (matrix_entry_norm_le_operator _ (vertexIndex i a) (vertexIndex i b)).trans
        (expectedOriginalProfileResolvent_norm_le (fun _ => uniformRealEntryLaw) S (Matrix.scalar ι z) hξ))
  exact h.trans_eq (by ring)

theorem uniform_original_dyson_residual
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hRow : ∀ i, ∑ j, S i j = 1) (hCol : ∀ j, ∑ i, S i j = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ i j, S i j ≤ ε) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : ι) :
    let G := expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S (Matrix.scalar ι z) ξ
    let m := fun j => vertexBlock G j j
    ‖((spectralShiftBlock z - ξ • 1) - independentProfileCovariance S m i) * m i - 1‖ ≤
      2 * uniformDysonRowError ε ξ := by
  intro G m
  apply finTwoMatrix_norm_le_of_entries _ (uniformDysonRowError_nonneg hε hξ)
  intro a b
  have he : (((spectralShiftBlock z - ξ • 1) - independentProfileCovariance S m i) * m i - 1) a b =
      ((spectralShiftBlock z - ξ • 1) * m i) a b - (independentProfileCovariance S m i * m i) a b -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
    rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.sub_apply]
  rw [he]
  dsimp only [m]
  fin_cases a
  · have h := uniform_original_upper_dyson_row S hS hRow hε hMax z hξ i (vertexIndex i b)
    change ‖((spectralShiftBlock z - ξ • 1) * vertexBlock G i i) 0 b -
      (independentProfileCovariance S (fun j => vertexBlock G j j) i * vertexBlock G i i) 0 b -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 b‖ ≤ _
    rw [vertexBlock_spectral_upper, independent_covariance_vertex_upper]
    fin_cases b <;> simpa [G, Matrix.one_apply, vertexIndex] using! h
  · have h := uniform_original_lower_dyson_row S hS hCol hε hMax z hξ i (vertexIndex i b)
    change ‖((spectralShiftBlock z - ξ • 1) * vertexBlock G i i) 1 b -
      (independentProfileCovariance S (fun j => vertexBlock G j j) i * vertexBlock G i i) 1 b -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 b‖ ≤ _
    rw [vertexBlock_spectral_lower, independent_covariance_vertex_lower]
    fin_cases b <;> simpa [G, Matrix.one_apply, vertexIndex] using! h

theorem uniform_original_vertex_large_height_bound
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hRow : ∀ i, ∑ j, S i j = 1) (hCol : ∀ j, ∑ i, S i j = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ i j, S i j ≤ ε) (z : ℂ)
    {η : ℝ} (hη : 4 < η) (i : ι) :
    ‖vertexBlock (expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S (Matrix.scalar ι z)
        ((η : ℂ) * Complex.I)) i i - dysonReferenceBlock (ellipticDysonV 0 z η) (ellipticDysonB 0 z η)‖ ≤
      (2 / η) * (2 * uniformDysonRowError ε ((η : ℂ) * Complex.I)) / (1 - 2 * (2 / η) ^ 2) := by
  have hη0 : 0 < η := by linarith
  have hξ : 0 < (((η : ℂ) * Complex.I).im) := by simpa using! hη0
  let sol := ellipticDysonSolution (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη0 z
  let m := fun j => vertexBlock (expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw)
    S (Matrix.scalar ι z) ((η : ℂ) * Complex.I)) j j
  let M := dysonReferenceBlock sol.v sol.b
  have hM : ‖M‖ ≤ 2 / η := (sol.matrix_norm_le hη0).trans
    (div_le_div_of_nonneg_right (by norm_num) hη0.le)
  have hm (j : ι) : ‖m j‖ ≤ 2 / η := by simpa using! uniform_original_vertexBlock_norm_le S z hξ j
  have hRoot : M * (spectralShiftBlock z - ((η : ℂ) * Complex.I) • 1 - ellipticCovarianceMap 0 M) = 1 :=
    sol.matrix_left_inverse
  have hRes (j : ι) : ‖((spectralShiftBlock z - ((η : ℂ) * Complex.I) • 1) -
      independentProfileCovariance S m j) * m j - 1‖ ≤ 2 * uniformDysonRowError ε ((η : ℂ) * Complex.I) :=
    uniform_original_dyson_residual S hS hRow hCol hε hMax z hξ j
  exact independent_profile_finite_dyson_contraction S hS hRow hCol m M z ((η : ℂ) * Complex.I)
    (by positivity : 0 ≤ 2 / η) (mul_nonneg (by norm_num) (uniformDysonRowError_nonneg hε hξ))
    hM hm hRoot hRes (large_height_contraction_factor hη) i

end PeriodicBands
