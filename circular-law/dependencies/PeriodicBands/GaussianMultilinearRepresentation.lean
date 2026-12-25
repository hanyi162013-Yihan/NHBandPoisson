module

public import PeriodicBands.GaussianScalarLogBounds

/-! # Every actual Gaussian multilinear form has an explicit multiaffine block-polynomial representation -/

@[expose] public section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
namespace PeriodicBands
theorem gaussian_coordinate_selector_sum {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Option (Fin d), (if j = some i then (1 : ℂ) else 0) * gaussianAffineFeature j x) = (x i : ℂ) := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, gaussianAffineFeature]
theorem gaussian_multilinear_polynomial_representation {N : ℕ} (k : Fin N → ℕ)
    (q : MultilinearMap ℂ (fun i : Fin N => Fin (k i) → ℂ) ℂ)
    (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    q (fun i j => (x i j : ℂ)) =
      gaussianBlockPolynomial k Finset.univ
        (fun f : (i : Fin N) → Fin (k i) => q (fun i => Pi.single (f i) 1))
        (fun f i j => if j = some (f i) then 1 else 0) x := by
  have hVec (i : Fin N) : (fun j => (x i j : ℂ)) =
      ∑ j : Fin (k i), (x i j : ℂ) • Pi.single j (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = q (fun i => ∑ j : Fin (k i), (x i j : ℂ) • Pi.single j (1 : ℂ)) := congrArg q (funext hVec)
    _ = ∑ f : (i : Fin N) → Fin (k i), q (fun i => (x i (f i) : ℂ) • Pi.single (f i) (1 : ℂ)) := q.map_sum _
    _ = ∑ f : (i : Fin N) → Fin (k i), q (fun i => Pi.single (f i) (1 : ℂ)) * ∏ i, (x i (f i) : ℂ) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [q.map_smul_univ, smul_eq_mul, mul_comm]
    _ = _ := by
      unfold gaussianBlockPolynomial finiteBlockPolynomial blockLinearCombination
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, gaussianAffineFeature]
end PeriodicBands
