module

public import NHBandPoisson.ComplexGaussianProjectionFamily
public import NHBandPoisson.BlockProjectorDirectionOverlap
public import NHBandPoisson.GaussianCovarianceReadout

/-! The complex Gram entries determine the real covariance of all
projected real and imaginary parts. Unit directions give a compact
entry bound independently of the dimension of the original block. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Matrix NNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def complexProjectionGram (a : I → J → ℂ) : Matrix I I ℂ :=
  fun i k ↦ ∑ j, conj (a i j) * a k j

def realCovarianceOfComplexGram (σ : ℝ≥0) (G : Matrix I I ℂ) : Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  fun p q ↦ (σ : ℝ) * if p.2 = q.2 then (G p.1 q.1).re
    else if p.2 = 0 then -(G p.1 q.1).im else (G p.1 q.1).im

set_option maxHeartbeats 1600000 in
theorem complexProjectionRealCovariance_eq_complexGram (σ : ℝ≥0) (a : I → J → ℂ) :
    complexProjectionRealCovariance σ a = realCovarianceOfComplexGram σ (complexProjectionGram a) := by
  ext ⟨i, p⟩ ⟨k, q⟩
  fin_cases p <;> fin_cases q <;>
    simp [complexProjectionRealCovariance, realCovarianceOfComplexGram, complexProjectionGram,
      complexProjectionRealMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Complex.re_sum, Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib] <;>
    (apply Finset.sum_congr rfl
     intro j _
     ring_nf
     rw [Real.sq_sqrt σ.coe_nonneg]
     ring)

def complexProjectionCovarianceCone (σ : ℝ≥0) (a : I → J → ℂ) : GaussianCovarianceCone (I × Fin 2) :=
  ⟨complexProjectionRealCovariance σ a, posSemidef_complexProjectionRealCovariance σ a⟩

theorem continuous_complexProjectionCovarianceCone (σ : ℝ≥0) :
    Continuous (complexProjectionCovarianceCone (I := I) (J := J) σ) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  rw [show (fun a : I → J → ℂ ↦ complexProjectionRealCovariance σ a p q) =
      fun a ↦ realCovarianceOfComplexGram σ (complexProjectionGram a) p q from
    funext fun a ↦ congrFun (congrFun (complexProjectionRealCovariance_eq_complexGram σ a) p) q]
  unfold realCovarianceOfComplexGram complexProjectionGram
  split_ifs <;> fun_prop

theorem abs_complexProjectionRealCovariance_le (σ : ℝ≥0) {a : I → J → ℂ}
    (ha : ∀ i, directionLengthSq (a i) = 1) (p q : I × Fin 2) :
    |complexProjectionRealCovariance σ a p q| ≤ σ := by
  rw [complexProjectionRealCovariance_eq_complexGram]
  let g := complexProjectionGram a p.1 q.1
  have hsq : ‖g‖ ^ 2 ≤ 1 := norm_sq_inner_le_one_of_directionLengthSq_eq_one (ha p.1) (ha q.1)
  have hg : ‖g‖ ≤ 1 := by nlinarith [norm_nonneg g]
  change |(σ : ℝ) * (if p.2 = q.2 then g.re else if p.2 = 0 then -g.im else g.im)| ≤ (σ : ℝ)
  rw [abs_mul, abs_of_nonneg σ.coe_nonneg]
  calc
    _ ≤ (σ : ℝ) * 1 := by
      apply mul_le_mul_of_nonneg_left _ σ.coe_nonneg
      split_ifs
      · exact (Complex.abs_re_le_norm _).trans hg
      · rw [abs_neg]
        exact (Complex.abs_im_le_norm _).trans hg
      · exact (Complex.abs_im_le_norm _).trans hg
    _ = _ := mul_one _

end NHBandPoisson
