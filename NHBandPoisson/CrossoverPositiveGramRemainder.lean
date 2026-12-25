module

public import NHBandPoisson.CrossoverAffineInverseRemainder
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! The positive Gram deviation evaluated on adjacent affine
increments agrees with its degree-four deviation series. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverPositiveAffineGramDeviation (X Y : M) (t : ℝ) : M :=
  let g := crossoverMatrixAffine X t
  let h := crossoverMatrixAffine Y t
  (1 / 3 : ℂ) • (g⁻¹ * (gᴴ)⁻¹ + 1 + h * hᴴ) - 1

theorem crossoverPositiveAffineGramDeviation_eq_ginibrePositiveGramDeviation
    (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (t : ℝ) :
    crossoverPositiveAffineGramDeviation X Y t =
      ginibrePositiveGramDeviation
        (crossoverMatrixAffine Y t * (crossoverMatrixAffine Y t)ᴴ - 1)
        ((crossoverMatrixAffine X t)ᴴ * crossoverMatrixAffine X t - 1) := by
  unfold crossoverPositiveAffineGramDeviation ginibrePositiveGramDeviation
  dsimp only
  rw [add_sub_cancel, Matrix.mul_inv_rev]
  module

theorem conjTranspose_crossoverMatrixAffine (X : M) (t : ℝ) :
    (crossoverMatrixAffine X t)ᴴ = crossoverMatrixAffine Xᴴ t := by
  simp [crossoverMatrixAffine, Matrix.conjTranspose_smul]

theorem isBigO_crossoverPositiveAffineGramDeviation_sub_series (X Y : M) :
    (fun t : ℝ ↦ crossoverPositiveAffineGramDeviation X Y t -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverPositiveGramDeviationSeries X Y)) =O[𝓝 0]
      (fun t : ℝ ↦ (t : ℂ) ^ 5) := by
  let G (Z : M) (t : ℝ) := (crossoverMatrixAffine Z t)⁻¹
  let P (Z : M) (t : ℝ) := crossoverMatrixPolynomialEval (t : ℂ) (crossoverPositiveNeumannPolynomial Z)
  have hG (Z : M) : G Z =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_norm_crossoverMatrixAffine_inv_le Z] with t ht
    simpa only [G, norm_one, mul_one] using ht.2
  have hP (Z : M) : P Z =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)) :=
    ((continuous_crossoverMatrixPolynomialEval (crossoverPositiveNeumannPolynomial Z)).comp
      Complex.continuous_ofReal).continuousAt.isBigO
  have hD (Z : M) : (fun t ↦ G Z t - P Z t) =O[𝓝 (0 : ℝ)] (fun t ↦ (t : ℂ) ^ 5) :=
    isBigO_crossoverMatrixAffine_inv_sub_neumann Z
  have hProd :
      (fun t ↦ G X t * G Xᴴ t - P X t * P Xᴴ t) =O[𝓝 (0 : ℝ)] (fun t ↦ (t : ℂ) ^ 5) := by
    have h₁ := (isBigO_matrix_mul_entrywise (hD X) (hG Xᴴ)).congr_right (fun _ ↦ mul_one _)
    have h₂ := (isBigO_matrix_mul_entrywise (hP X) (hD Xᴴ)).congr_right (fun _ ↦ one_mul _)
    refine (h₁.add h₂).congr_left fun t ↦ ?_
    noncomm_ring
  refine (hProd.const_smul_left (1 / 3 : ℂ)).congr_left fun t ↦ ?_
  change (1 / 3 : ℂ) • (G X t * G Xᴴ t - P X t * P Xᴴ t) = _
  unfold crossoverPositiveAffineGramDeviation crossoverPositiveGramDeviationSeries
  simp only [conjTranspose_crossoverMatrixAffine, map_sub, map_smul, map_add, map_mul, map_one,
    crossoverMatrixPolynomialEval_monomial, pow_one]
  dsimp only [crossoverMatrixAffine, G, P]
  module

theorem isBigO_crossoverPositiveAffineGramDeviation_sub_degree_four (X Y : M) :
    (fun t : ℝ ↦ crossoverPositiveAffineGramDeviation X Y t -
      crossoverMatrixPolynomialEval (t : ℂ)
        (crossoverQuarticDeviation (crossoverPositiveGramLinear X Y)
          (crossoverPositiveGramQuadratic X Y) (crossoverPositiveGramCubic X)
          (crossoverPositiveGramQuartic X))) =O[𝓝 0]
      (fun t : ℝ ↦ (t : ℂ) ^ 5) := by
  have hHigh := isBigO_crossoverMatrixPolynomialEval_sub_of_coeff_eq _ _ 5
    (fun i hi ↦ coeff_crossoverPositiveGramDeviationSeries X Y i (by omega))
  exact (isBigO_crossoverPositiveAffineGramDeviation_sub_series X Y).triangle hHigh

end NHBandPoisson
