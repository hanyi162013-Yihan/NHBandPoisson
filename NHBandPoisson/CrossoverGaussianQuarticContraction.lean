module

public import NHBandPoisson.CrossoverGaussianFourthPairing

/-! A multilinear Gaussian quartic mean is a finite sum of its
basis coefficients contracted against the three covariance pairings. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

def crossoverGaussianQuarticContraction (K : Matrix I I ℝ) (F : E [×4]→L[ℝ] ℝ) : ℝ :=
  let b := EuclideanSpace.basisFun I ℝ
  ∑ r : Fin 4→I,
    F (fun i ↦ b (r i))*
      (K (r 0) (r 1)*K (r 2) (r 3)+K (r 0) (r 2)*K (r 1) (r 3)+K (r 0) (r 3)*K (r 1) (r 2))

set_option maxHeartbeats 6900000 in
theorem integral_crossoverGaussianQuarticContraction (K : Matrix I I ℝ) (hK : K.PosSemidef)
    (F : E [×4]→L[ℝ] ℝ) :
    (∫ x : E,F (fun _ ↦ x) ∂multivariateGaussian 0 K)=crossoverGaussianQuarticContraction K F := by
  let b := EuclideanSpace.basisFun I ℝ
  let p (i : I) : E→L[ℝ]ℝ := EuclideanSpace.proj i
  let μ := multivariateGaussian (0:E) K
  let G (r : Fin 4→I) (x : E) := x (r 0)*x (r 1)*x (r 2)*x (r 3)
  let c (r : Fin 4→I) := F (fun i ↦ b (r i))
  have hPoly (x : E) : F (fun _ ↦ x)=∑ r,c r*G r x := by
    have hSum : (∑ j,x j • b j)=x := by
      change (∑ j,b.toBasis.repr x j • b.toBasis j)=x
      exact b.toBasis.sum_repr x
    rw [← hSum]
    rw [F.map_sum (fun _ j ↦ x j • b j)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [F.map_smul_univ,Fin.prod_univ_four]
    simp only [c,G,smul_eq_mul]
    -- The product coefficients on the right use the original vector.
    rw [hSum]
    ring
  have hI (r : Fin 4→I) : Integrable (G r) μ :=
    (integrable_and_integral_four_linear_multivariateGaussian_zero K
      (p (r 0)) (p (r 1)) (p (r 2)) (p (r 3))).1
  have hM (r : Fin 4→I) : (∫ x,G r x ∂μ)=
      K (r 0) (r 1)*K (r 2) (r 3)+K (r 0) (r 2)*K (r 1) (r 3)+K (r 0) (r 3)*K (r 1) (r 2) :=
    integral_four_coordinates_multivariateGaussian_zero K hK (r 0) (r 1) (r 2) (r 3)
  change (∫ x,F (fun _ ↦ x) ∂μ)=_
  simp_rw [hPoly]
  rw [integral_finsetSum _ fun r _ ↦ (hI r).const_mul (c r)]
  simp only [integral_const_mul,hM,crossoverGaussianQuarticContraction,b,c]

end NHBandPoisson
