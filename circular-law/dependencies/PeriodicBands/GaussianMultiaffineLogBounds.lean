module

public import PeriodicBands.GaussianLogTensorStep
public import PeriodicBands.GaussianVectorBlockPolynomial
public import EllipticLaw.Appendix.CoordinateResampling

/-! # Equation (C.9) for actual finite-dimensional Hilbert-valued Gaussian multiaffine block polynomials -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem gaussian_multiaffine_vector_log_bounds_C9 {N : ℕ} {α : Type*} [Fintype α]
    (k : Fin N → ℕ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) (S : Finset (Fin N)) :
    ∀ (κ : Type*) [Fintype κ] (c : α → κ → ℂ),
      GaussianLogGapBounds (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i)))))
        (gaussianVectorBlockPolynomial k S c a) S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro κ _ c
    have hFun : gaussianVectorBlockPolynomial k ∅ c a =
        (fun _ => WithLp.toLp 2 (fun h => ∑ r, c r h)) :=
      funext (gaussian_vector_block_polynomial_empty k c a)
    rw [hFun]
    exact constant_gaussian_log_gap_bounds _ _
  | @insert i S hi ih =>
    intro κ _ c
    let P := gaussianVectorBlockPolynomial k (insert i S) c a
    let Q := gaussianVectorBlockPolynomial k S (gaussianBlockSplitCoefficients k c a i) a
    let μ := Measure.pi (fun j => stdGaussian (EuclideanSpace ℝ (Fin (k j))))
    have hOld : GaussianLogGapBounds μ Q S.card :=
      ih (Option (Fin (k i)) × κ) (gaussianBlockSplitCoefficients k c a i)
    have hEval (p : ((j : Fin N) → EuclideanSpace ℝ (Fin (k j))) × EuclideanSpace ℝ (Fin (k i))) :
        P (Function.update p.1 i p.2) = gaussianSliceEvaluation (Q p.1) p.2 := by
      have h := gaussian_vector_block_polynomial_slice k (insert i S) c a i
        (Finset.mem_insert_self _ _) p.1 p.2
      simpa only [P, Q, Finset.erase_insert hi] using h
    have hStep := gaussian_log_tensor_evaluation_step μ P Q
      (gaussian_vector_block_polynomial_continuous k (insert i S) c a).measurable
      (gaussian_vector_block_polynomial_continuous k S (gaussianBlockSplitCoefficients k c a i) a).measurable
      (fun p => Function.update p.1 i p.2)
      (coordinateResampling_measurePreserving (fun j => stdGaussian (EuclideanSpace ℝ (Fin (k j)))) i)
      hEval hOld
    simpa only [Finset.card_insert_of_notMem hi, μ, P] using hStep

end PeriodicBands
