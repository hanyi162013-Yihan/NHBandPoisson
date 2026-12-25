module

public import PeriodicBands.GaussianMultilinearRepresentation

/-! # Multilinear forms of augmented affine Gaussian coordinate vectors have explicit actual block-polynomial coefficients -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem gaussian_augmented_multilinear_polynomial_representation {N : ℕ} (k : Fin N → ℕ)
    (q : MultilinearMap ℂ (fun i : Fin N => Option (Fin (k i)) → ℂ) ℂ)
    (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    q (fun i j => gaussianAffineFeature j (x i)) =
      gaussianBlockPolynomial k Finset.univ
        (fun f : (i : Fin N) → Option (Fin (k i)) => q (fun i => Pi.single (f i) 1))
        (fun f i j => if j = f i then 1 else 0) x := by
  classical
  have hVec (i : Fin N) : (fun j => gaussianAffineFeature j (x i)) =
      ∑ j : Option (Fin (k i)), gaussianAffineFeature j (x i) • Pi.single j (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = q (fun i => ∑ j : Option (Fin (k i)), gaussianAffineFeature j (x i) • Pi.single j (1 : ℂ)) :=
      congrArg q (funext hVec)
    _ = ∑ f : (i : Fin N) → Option (Fin (k i)), q (fun i => gaussianAffineFeature (f i) (x i) • Pi.single (f i) (1 : ℂ)) :=
      q.map_sum _
    _ = ∑ f : (i : Fin N) → Option (Fin (k i)), q (fun i => Pi.single (f i) (1 : ℂ)) *
        ∏ i, gaussianAffineFeature (f i) (x i) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [q.map_smul_univ, smul_eq_mul, mul_comm]
    _ = _ := by
      unfold gaussianBlockPolynomial finiteBlockPolynomial blockLinearCombination
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end PeriodicBands
