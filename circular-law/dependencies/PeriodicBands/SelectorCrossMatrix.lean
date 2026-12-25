module

public import PeriodicBands.GaussianMatrixEnergy
public import PeriodicBands.QuadraticFairDecoupling
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Deterministic contraction and trace budget for a selector cross-block -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def selectorProjection {ι : Type*} [DecidableEq ι] (σ : ι → Bool) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => EllipticLaw.bernoulliBit (σ i))

def selectorCrossMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (σ : ι → Bool) : Matrix ι ι ℝ :=
  selectorProjection σ * H * (1 - selectorProjection σ)

theorem selectorCrossMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (σ : ι → Bool) (i j : ι) :
    selectorCrossMatrix H σ i j = EllipticLaw.bernoulliBit (σ i) * H i j *
      (1 - EllipticLaw.bernoulliBit (σ j)) := by
  simp [selectorCrossMatrix, selectorProjection, Matrix.diagonal_mul,
    Matrix.mul_diagonal, mul_sub]

theorem selectorProjection_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → Bool) :
    ‖selectorProjection σ‖ ≤ 1 ∧ ‖(1 : Matrix ι ι ℝ) - selectorProjection σ‖ ≤ 1 := by
  have hDiag : (1 : Matrix ι ι ℝ) - selectorProjection σ =
      Matrix.diagonal (fun i => 1 - EllipticLaw.bernoulliBit (σ i)) := by
    ext i j
    by_cases h : i = j <;> simp [selectorProjection, h]
  rw [hDiag, selectorProjection, Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
  constructor <;> apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;> intro i <;>
    cases σ i <;> norm_num [EllipticLaw.bernoulliBit]

theorem real_positive_contraction_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) : ‖H‖ ≤ 1 := by
  conv_lhs => rw [hH.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs,
    abs_of_nonneg (hH.eigenvalues_nonneg i)] using
    (real_positive_contraction_eigenvalues H hH hIH i).2

theorem real_positive_contraction_frobenius_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) :
    (∑ i, ∑ j, H i j ^ 2) ≤ H.trace := by
  let e := Unitary.conjStarAlgAut ℝ _ hH.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal hH.isHermitian.eigenvalues
  have hEq : H = e D := by simpa only [e, D, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
    using hH.isHermitian.spectral_theorem
  have hD : (D - D * D).PosSemidef := by
    have hDiag : D - D * D = Matrix.diagonal (fun i =>
        hH.isHermitian.eigenvalues i - hH.isHermitian.eigenvalues i ^ 2) := by
      simp [D, ← Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_sub, pow_two]
    rw [hDiag]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ hH.isHermitian.eigenvalues i - hH.isHermitian.eigenvalues i ^ 2
    have hi := real_positive_contraction_eigenvalues H hH hIH i
    nlinarith [hi.1, hi.2]
  have hSq : (H - H * H).PosSemidef := by
    rw [hEq, ← map_mul, ← map_sub]
    exact hD.mul_mul_conjTranspose_same _
  have hTrace : (H * H).trace ≤ H.trace := by
    have h := hSq.trace_nonneg
    rw [Matrix.trace_sub] at h
    linarith
  have hTranspose : H.transpose = H := by simpa using hH.isHermitian.eq
  have hGram : (H * H).trace = ∑ i, ∑ j, H i j ^ 2 := by
    simpa only [hTranspose] using real_gram_trace_energy H
  rw [hGram] at hTrace
  exact hTrace

theorem real_gram_cap_of_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ‖A‖ ≤ 1) : (1 - A * A.transpose).PosSemidef := by
  have hAT : ‖A.transpose‖ = ‖A‖ := by simpa using Matrix.l2_opNorm_conjTranspose A
  have hGram : (A * A.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hGram.isHermitian) ?_
  intro x
  have hv := A.transpose.l2_opNorm_mulVec (WithLp.toLp 2 x)
  have hNorm : ‖WithLp.toLp 2 (A.transpose *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
    calc
      _ ≤ ‖A.transpose‖ * ‖WithLp.toLp 2 x‖ := hv
      _ ≤ 1 * ‖WithLp.toLp 2 x‖ := mul_le_mul_of_nonneg_right (hAT.trans_le hA) (norm_nonneg _)
      _ = _ := one_mul _
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hSq
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec]
  simpa only [Matrix.transpose_transpose, dotProduct, ← pow_two] using sub_nonneg.mpr hSq

theorem selectorCrossMatrix_gram_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) (σ : ι → Bool) :
    (1 - selectorCrossMatrix H σ * (selectorCrossMatrix H σ).transpose).PosSemidef := by
  let A := selectorCrossMatrix H σ
  have hP := selectorProjection_norm_le_one σ
  have hNormH := real_positive_contraction_norm_le_one H hH hIH
  have hA : ‖A‖ ≤ 1 := by
    calc
      _ ≤ ‖selectorProjection σ * H‖ * ‖1 - selectorProjection σ‖ := norm_mul_le _ _
      _ ≤ (‖selectorProjection σ‖ * ‖H‖) * ‖1 - selectorProjection σ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hP.1 hNormH (norm_nonneg _) zero_le_one)
        hP.2 (norm_nonneg _) (by positivity)
      _ = 1 := by norm_num
  exact real_gram_cap_of_norm_le_one A hA

theorem selectorCrossMatrix_frobenius_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) (σ : ι → Bool) :
    (∑ i, ∑ j, selectorCrossMatrix H σ i j ^ 2) ≤ H.trace := by
  apply le_trans _ (real_positive_contraction_frobenius_le_trace H hH hIH)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [selectorCrossMatrix_apply]
  cases σ i <;> cases σ j <;> norm_num [EllipticLaw.bernoulliBit, sq_nonneg]

end PeriodicBands
