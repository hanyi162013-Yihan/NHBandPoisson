module

public import NHBandPoisson.CrossoverMatrixPolynomialRemainder
public import NHBandPoisson.CrossoverPositiveLocalCoefficients

/-! The inverse of an affine triangular increment agrees through
degree four with its Neumann polynomial, with a fifth-order remainder. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverMatrixAffine (X : M) (t : ℝ) : M :=
  1 + (t : ℂ) • X

theorem crossoverMatrixPolynomialEval_monomial_one_add (t : ℝ) (X : M) :
    crossoverMatrixPolynomialEval (t : ℂ) (1 + monomial 1 X) = crossoverMatrixAffine X t := by
  simp only [crossoverMatrixAffine, map_add, map_one, crossoverMatrixPolynomialEval_monomial, pow_one]

theorem crossoverMatrixInverse_sub_neumann_four (E : M) (h : IsUnit ((1 : M) + E).det) :
    ((1 : M) + E)⁻¹ - (1 - E + E ^ 2 - E ^ 3 + E ^ 4) = -(((1 : M) + E)⁻¹ * E ^ 5) := by
  let A := (1 : M) + E
  let N : M := 1 - E + E ^ 2 - E ^ 3 + E ^ 4
  have hMul : A * N = 1 + E ^ 5 := by unfold A N; noncomm_ring
  change A⁻¹ - N = _
  calc
    _ = A⁻¹ * (1 - A * N) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
    _ = _ := by rw [hMul, sub_add_cancel_left, Matrix.mul_neg]

theorem isBigO_matrix_mul_entrywise {α : Type*} {l : Filter α} {A B : α → M}
    {f g : α → ℂ} (hA : A =O[l] f) (hB : B =O[l] g) :
    (fun t ↦ A t * B t) =O[l] (fun t ↦ f t * g t) := by
  obtain ⟨a, ha, hA⟩ := hA.exists_pos
  obtain ⟨b, hb, hB⟩ := hB.exists_pos
  refine IsBigO.of_bound ((k : ℝ) * a * b) ?_
  filter_upwards [hA.bound, hB.bound] with t hhA hhB
  rw [norm_mul (f t) (g t)]
  calc
    _ ≤ (k : ℝ) * ‖A t‖ * ‖B t‖ := norm_mul_matrix_entrywise_le _ _
    _ ≤ (k : ℝ) * (a * ‖f t‖) * (b * ‖g t‖) := by gcongr
    _ = _ := by ring

theorem eventually_norm_crossoverMatrixAffine_inv_le (X : M) :
    ∀ᶠ t : ℝ in 𝓝 0, IsUnit (crossoverMatrixAffine X t).det ∧ ‖(crossoverMatrixAffine X t)⁻¹‖ ≤ 2 := by
  obtain ⟨δ, hδ, hInv⟩ := exists_ginibreInverse_near_one (k := k) zero_lt_one
  have hCont : Continuous (fun t : ℝ ↦ ‖(t : ℂ) • X‖) := by fun_prop
  have hT : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) • X‖) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, zero_smul, norm_zero] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [hT.eventually_le_const hδ] with t ht
  have hNear : ‖crossoverMatrixAffine X t - (1 : M)‖ ≤ δ := by
    simpa only [crossoverMatrixAffine, add_sub_cancel_left] using ht
  obtain ⟨hu, hN⟩ := hInv (crossoverMatrixAffine X t) hNear
  refine ⟨hu, ?_⟩
  have hOne : ‖(1 : M)‖ ≤ 1 := Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [show (crossoverMatrixAffine X t)⁻¹ =
      ((crossoverMatrixAffine X t)⁻¹ - (1 : M)) + 1 by abel]
  exact (norm_add_le _ _).trans ((add_le_add hN.le hOne).trans_eq (by norm_num))

theorem isBigO_crossoverMatrixAffine_inv_sub_neumann (X : M) :
    (fun t : ℝ ↦ (crossoverMatrixAffine X t)⁻¹ -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverPositiveNeumannPolynomial X)) =O[𝓝 0]
      (fun t : ℝ ↦ (t : ℂ) ^ 5) := by
  refine IsBigO.of_bound (2 * (k : ℝ) * ‖X ^ 5‖) ?_
  filter_upwards [eventually_norm_crossoverMatrixAffine_inv_le X] with t ht
  let E : M := (t : ℂ) • X
  have hEval : crossoverMatrixPolynomialEval (t : ℂ) (crossoverPositiveNeumannPolynomial X) =
      1 - E + E ^ 2 - E ^ 3 + E ^ 4 := by
    simp only [crossoverPositiveNeumannPolynomial, map_one, map_add, map_sub,
      crossoverMatrixPolynomialEval_monomial, E, pow_one, smul_pow]
  rw [hEval, crossoverMatrixAffine, crossoverMatrixInverse_sub_neumann_four E ht.1, norm_neg]
  dsimp only [E]
  rw [smul_pow, Matrix.mul_smul, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le _ _) (norm_nonneg _)).trans ?_
  calc
    _ ≤ ‖(t : ℂ) ^ 5‖ * ((k : ℝ) * 2 * ‖X ^ 5‖) := by gcongr; exact ht.2
    _ = _ := by ring

end NHBandPoisson
