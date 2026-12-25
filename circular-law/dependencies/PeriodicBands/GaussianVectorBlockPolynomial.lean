module

public import PeriodicBands.GaussianBlockPolynomial
public import PeriodicBands.GaussianCoefficientSlice

/-! # The Hilbert-valued Gaussian polynomial class is closed under actual coefficient-tensor extraction -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {N : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]

def gaussianVectorBlockPolynomial (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun h => gaussianBlockPolynomial k S (fun r => c r h) a x)

def gaussianBlockSplitCoefficients (k : Fin N → ℕ) (c : α → κ → ℂ)
    (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) (i : Fin N) :
    α → Option (Fin (k i)) × κ → ℂ := fun r jh => c r jh.2 * a r i jh.1

theorem gaussian_vector_block_polynomial_continuous (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) :
    Continuous (gaussianVectorBlockPolynomial k S c a) := by
  unfold gaussianVectorBlockPolynomial
  apply (PiLp.continuous_toLp 2 (fun _ : κ => ℂ)).comp
  apply continuous_pi
  intro h
  unfold gaussianBlockPolynomial finiteBlockPolynomial blockLinearCombination
  simp only [Fintype.sum_option, gaussianAffineFeature, mul_one]
  fun_prop

theorem gaussian_vector_block_polynomial_empty (k : Fin N → ℕ)
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    gaussianVectorBlockPolynomial k ∅ c a x = WithLp.toLp 2 (fun h => ∑ r, c r h) := by
  ext h
  simp only [gaussianVectorBlockPolynomial, gaussianBlockPolynomial, finiteBlockPolynomial,
    Finset.prod_empty, mul_one]

theorem gaussian_vector_block_polynomial_slice (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (i : Fin N) (hi : i ∈ S) (x : (j : Fin N) → EuclideanSpace ℝ (Fin (k j)))
    (z : EuclideanSpace ℝ (Fin (k i))) :
    gaussianVectorBlockPolynomial k S c a (Function.update x i z) =
      gaussianSliceEvaluation
        (gaussianVectorBlockPolynomial k (S.erase i) (gaussianBlockSplitCoefficients k c a i) a x) z := by
  ext h
  change gaussianBlockPolynomial k S (fun r => c r h) a (Function.update x i z) =
    ∑ j, gaussianBlockPolynomial k (S.erase i) (fun r => c r h * a r i j) a x * gaussianAffineFeature j z
  unfold gaussianBlockPolynomial
  conv_lhs => rw [← Finset.insert_erase hi]
  exact finiteBlockPolynomial_resample (fun _ => gaussianAffineFeature) (S.erase i) i (by simp) (fun r => c r h) a x z

end PeriodicBands
