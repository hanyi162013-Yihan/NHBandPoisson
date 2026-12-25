module

public import PeriodicBands.GaussianAugmentedMultilinear

/-! # Arbitrary complex real-linear labels in each Gaussian row have an explicit multiaffine representation -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def gaussianLinearLabelFeatureCoefficients {d k : ℕ}
    (A : Fin d → (Fin k → ℝ) →ₗ[ℝ] ℂ) : Option (Fin d) → Option (Fin k) → ℂ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some j, some p => A j (Pi.single p 1)

theorem complex_real_linear_gaussian_basis_expansion {k : ℕ}
    (A : (Fin k → ℝ) →ₗ[ℝ] ℂ) (x : EuclideanSpace ℝ (Fin k)) :
    A (fun p => x p) = ∑ p, A (Pi.single p 1) * (x p : ℂ) := by
  have hx : (fun p => x p) = ∑ p : Fin k, x p • Pi.single p (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [map_smul, Complex.real_smul]
  ring

theorem gaussian_linear_label_feature_sum {d k : ℕ}
    (A : Fin d → (Fin k → ℝ) →ₗ[ℝ] ℂ) (j : Option (Fin d))
    (x : EuclideanSpace ℝ (Fin k)) :
    (∑ p, gaussianLinearLabelFeatureCoefficients A j p * gaussianAffineFeature p x) =
      Option.elim j (1 : ℂ) (fun j => A j (fun p => x p)) := by
  cases j with
  | none => simp [Fintype.sum_option, gaussianLinearLabelFeatureCoefficients, gaussianAffineFeature]
  | some j =>
    simp only [Fintype.sum_option, gaussianLinearLabelFeatureCoefficients, gaussianAffineFeature,
      zero_mul, zero_add, Option.elim_some]
    exact (complex_real_linear_gaussian_basis_expansion (A j) x).symm

theorem gaussian_augmented_linear_label_polynomial_representation {N : ℕ}
    (d k : Fin N → ℕ)
    (q : MultilinearMap ℂ (fun i : Fin N => Option (Fin (d i)) → ℂ) ℂ)
    (A : (i : Fin N) → Fin (d i) → (Fin (k i) → ℝ) →ₗ[ℝ] ℂ)
    (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    q (fun i j => Option.elim j (1 : ℂ) (fun j => A i j (fun p => x i p))) =
      gaussianBlockPolynomial k Finset.univ
        (fun f : (i : Fin N) → Option (Fin (d i)) => q (fun i => Pi.single (f i) 1))
        (fun f i p => gaussianLinearLabelFeatureCoefficients (A i) (f i) p) x := by
  let v := fun i j => Option.elim j (1 : ℂ) (fun j => A i j (fun p => x i p))
  have hVec (i : Fin N) : v i = ∑ j, v i j • Pi.single j (1 : ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = q (fun i => ∑ j, v i j • Pi.single j (1 : ℂ)) := congrArg q (funext hVec)
    _ = ∑ f : (i : Fin N) → Option (Fin (d i)), q (fun i => v i (f i) • Pi.single (f i) (1 : ℂ)) := q.map_sum _
    _ = ∑ f : (i : Fin N) → Option (Fin (d i)), q (fun i => Pi.single (f i) 1) * ∏ i, v i (f i) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [q.map_smul_univ, smul_eq_mul, mul_comm]
    _ = _ := by
      unfold gaussianBlockPolynomial finiteBlockPolynomial blockLinearCombination
      simp_rw [gaussian_linear_label_feature_sum]
      rfl

end PeriodicBands
