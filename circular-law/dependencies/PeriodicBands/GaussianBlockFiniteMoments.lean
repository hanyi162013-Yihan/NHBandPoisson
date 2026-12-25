module

public import PeriodicBands.FiniteMomentProducts
public import PeriodicBands.GaussianFeatureFiniteMoments
public import PeriodicBands.GaussianBlockPolynomial

/-! # Actual finite Gaussian multiaffine scalar polynomials have all finite natural moments -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped ENNReal BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem gaussian_block_polynomial_all_nat_memLp {N : ℕ} {α : Type*} [Fintype α]
    (k : Fin N → ℕ) (S : Finset (Fin N)) (c : α → ℂ)
    (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) (p : ℕ) :
    MemLp (gaussianBlockPolynomial k S c a) (p : ℝ≥0∞)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) := by
  classical
  let μ := Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))
  unfold gaussianBlockPolynomial finiteBlockPolynomial
  apply memLp_finsetSum
  intro r hr
  apply MemLp.const_mul
  apply all_nat_memLp_finset_product
  intro i hi q
  have hLocal : MemLp (blockLinearCombination (fun _ => gaussianAffineFeature) (a r) i)
      (q : ℝ≥0∞) (stdGaussian (EuclideanSpace ℝ (Fin (k i)))) := by
    unfold blockLinearCombination
    exact memLp_finsetSum _ (fun j _ => (gaussian_affine_feature_all_nat_memLp j q).const_mul _)
  exact hLocal.comp_measurePreserving
    (measurePreserving_eval (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i)))) i)

theorem gaussian_block_polynomial_norm_four_integrable {N : ℕ} {α : Type*} [Fintype α]
    (k : Fin N → ℕ) (S : Finset (Fin N)) (c : α → ℂ)
    (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) :
    Integrable (fun x => ‖gaussianBlockPolynomial k S c a x‖ ^ 4)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) :=
  (gaussian_block_polynomial_all_nat_memLp k S c a 4).integrable_norm_pow (by norm_num)

end PeriodicBands
