module

public import NHBandPoisson.CrossoverGaussianFourthPairing

/-! The fourth moment of a complex polynomial in real Gaussian
coordinates is the linear combination of the three real covariance
pairings. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
local notation "E" => EuclideanSpace ℝ I

def crossoverGaussianComplexQuarticPairing (K : Matrix I I ℝ)
    (p : Fin 4→B→I) (c : Fin 4→B→ℂ) : ℂ :=
  ∑ u : Fin 4→B,(∏ i,c i (u i))*
    ((K (p 0 (u 0)) (p 1 (u 1))*K (p 2 (u 2)) (p 3 (u 3))+
      K (p 0 (u 0)) (p 2 (u 2))*K (p 1 (u 1)) (p 3 (u 3))+
      K (p 0 (u 0)) (p 3 (u 3))*K (p 1 (u 1)) (p 2 (u 2)):ℝ):ℂ)

set_option maxHeartbeats 5000000 in
theorem integrable_and_integral_prod_crossoverComplexGaussianCoordinates
    (K : Matrix I I ℝ) (hK : K.PosSemidef) (p : Fin 4→B→I) (c : Fin 4→B→ℂ) :
    let μ := multivariateGaussian (0:E) K
    let X (x : E) := ∏ i,∑ b,c i b*(x (p i b):ℂ)
    Integrable X μ ∧
      (∫ x,X x ∂μ)=crossoverGaussianComplexQuarticPairing K p c := by
  intro μ X
  let Y (u : Fin 4→B) (x : E) := ∏ i,x (p i (u i))
  let a (u : Fin 4→B) := ∏ i,c i (u i)
  have hX (x : E) : X x=∑ u,a u*(Y u x:ℂ) := by
    unfold X
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    simp only [Y,a,Complex.ofReal_prod]
  have hY (u : Fin 4→B) : Integrable (Y u) μ := by
    simp only [Y,Fin.prod_univ_four]
    exact (integrable_and_integral_four_linear_multivariateGaussian_zero K
      (EuclideanSpace.proj (p 0 (u 0))) (EuclideanSpace.proj (p 1 (u 1)))
      (EuclideanSpace.proj (p 2 (u 2))) (EuclideanSpace.proj (p 3 (u 3)))).1
  have hI (u : Fin 4→B) : Integrable (fun x ↦ a u*(Y u x:ℂ)) μ :=
    ((hY u).ofReal (𝕜:=ℂ)).const_mul _
  have hX' : X=fun x ↦ ∑ u,a u*(Y u x:ℂ) := funext hX
  rw [hX']
  refine ⟨integrable_finsetSum _ fun u _ ↦ hI u,?_⟩
  change (∫ x,(∑ u,a u*(Y u x:ℂ)) ∂μ)=_
  rw [integral_finsetSum _ fun u _ ↦ hI u]
  unfold crossoverGaussianComplexQuarticPairing
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_const_mul,integral_complex_ofReal]
  have h := integral_four_coordinates_multivariateGaussian_zero K hK
    (p 0 (u 0)) (p 1 (u 1)) (p 2 (u 2)) (p 3 (u 3))
  simpa only [a,Y,Fin.prod_univ_four] using congrArg (fun z : ℝ ↦ a u*(z:ℂ)) h

end NHBandPoisson
