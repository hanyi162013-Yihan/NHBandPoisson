module

public import EllipticLaw.Appendix.FiniteMatrixDysonContraction

/-! # Two-block Dyson contraction for general doubly stochastic profiles

Upper diagonal self-energy uses S, and lower diagonal self-energy uses its
transpose. Profile symmetry is unnecessary for the independent-entry model.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem probability_weighted_complex_norm_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hSum : ∑ i, w i = 1) (f : ι → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, (w i : ℂ) * f i‖ ≤ B := by
  calc
    _ ≤ ∑ i, ‖(w i : ℂ) * f i‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖f i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i))
    _ = B := by rw [← Finset.sum_mul, hSum, one_mul]

def independentProfileCovariance (S : Matrix ι ι ℝ)
    (m : ι → Matrix (Fin 2) (Fin 2) ℂ) (i : ι) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![∑ j, (S i j : ℂ) * m j 1 1, 0; 0, ∑ j, (S j i : ℂ) * m j 0 0]

theorem independentProfileCovariance_sub (S : Matrix ι ι ℝ)
    (m n : ι → Matrix (Fin 2) (Fin 2) ℂ) (i : ι) :
    independentProfileCovariance S (fun j => m j - n j) i =
      independentProfileCovariance S m i - independentProfileCovariance S n i := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [independentProfileCovariance, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem independentProfileCovariance_constant (S : Matrix ι ι ℝ)
    (hRow : ∀ i, ∑ j, S i j = 1) (hCol : ∀ j, ∑ i, S i j = 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (i : ι) :
    independentProfileCovariance S (fun _ => M) i = ellipticCovarianceMap 0 M := by
  have hR : (∑ j, (S i j : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hRow, Complex.ofReal_one]
  have hC : (∑ j, (S j i : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hCol, Complex.ofReal_one]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [independentProfileCovariance, ellipticCovarianceMap, ← Finset.sum_mul, hR, hC]

theorem independentProfileCovariance_norm_bound (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hRow : ∀ i, ∑ j, S i j = 1) (hCol : ∀ j, ∑ i, S i j = 1)
    (m : ι → Matrix (Fin 2) (Fin 2) ℂ) {B : ℝ} (hB : 0 ≤ B) (hm : ∀ j, ‖m j‖ ≤ B) (i : ι) :
    ‖independentProfileCovariance S m i‖ ≤ 2 * B := by
  apply finTwoMatrix_norm_le_of_entries _ hB
  intro a b
  fin_cases a <;> fin_cases b
  · exact probability_weighted_complex_norm_bound (S i) (hS i) (hRow i) (fun j => m j 1 1) hB
      (fun j => (matrix_entry_norm_le_operator (m j) 1 1).trans (hm j))
  · simpa [independentProfileCovariance] using hB
  · simpa [independentProfileCovariance] using hB
  · exact probability_weighted_complex_norm_bound (fun j => S j i) (fun j => hS j i) (hCol i)
      (fun j => m j 0 0) hB (fun j => (matrix_entry_norm_le_operator (m j) 0 0).trans (hm j))

theorem independent_profile_finite_dyson_contraction
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hRow : ∀ i, ∑ j, S i j = 1) (hCol : ∀ j, ∑ i, S i j = 1)
    (m : ι → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (z ξ : ℂ)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hM : ‖M‖ ≤ L) (hm : ∀ i, ‖m i‖ ≤ L)
    (hRoot : M * (spectralShiftBlock z - ξ • 1 - ellipticCovarianceMap 0 M) = 1)
    (hResidual : ∀ i, ‖((spectralShiftBlock z - ξ • 1) - independentProfileCovariance S m i) * m i - 1‖ ≤ δ)
    (hSmall : 2 * L ^ 2 < 1) : ∀ i, ‖m i - M‖ ≤ L * δ / (1 - 2 * L ^ 2) := by
  let A := spectralShiftBlock z - ξ • 1 - ellipticCovarianceMap 0 M
  let g := fun i => independentProfileCovariance S (fun j => m j - M) i
  have hgEq (i : ι) : g i = independentProfileCovariance S m i - ellipticCovarianceMap 0 M := by
    dsimp only [g]
    rw [independentProfileCovariance_sub, independentProfileCovariance_constant S hRow hCol]
  apply finite_algebra_dyson_contraction m M A hRoot g hL (by norm_num : (0 : ℝ) ≤ 2) hδ hM hm _ _ hSmall
  · intro i
    exact independentProfileCovariance_norm_bound S hS hRow hCol _ (norm_nonneg _)
      (fun j => norm_le_pi_norm (fun k => m k - M) j) i
  · intro i
    have he : A - g i = (spectralShiftBlock z - ξ • 1) - independentProfileCovariance S m i := by
      rw [hgEq]
      dsimp only [A]
      abel
    rw [he]
    exact hResidual i

end PeriodicBands
