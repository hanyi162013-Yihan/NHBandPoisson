module

public import NHBandPoisson.ExponentialPowerScoreCovariance
public import Mathlib.Algebra.Polynomial.Roots

/-! Distinct moments of order at least two have a nondegenerate
limiting Gaussian covariance. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Polynomial ProbabilityTheory Set
open scoped Matrix Polynomial

namespace NHBandPoisson

def exponentialPowerScorePolynomial (k : ℕ) : ℝ[X] :=
  X ^ k - C (k.factorial : ℝ) - C ((k : ℝ) * (k.factorial : ℝ)) * (X - 1)

theorem eval_exponentialPowerScorePolynomial (k : ℕ) (x : ℝ) :
    (exponentialPowerScorePolynomial k).eval x = exponentialPowerScore k x := by
  simp [exponentialPowerScorePolynomial, exponentialPowerScore, centeredExponentialPower]

theorem coeff_exponentialPowerScorePolynomial (k d : ℕ) (hd : 2 ≤ d) :
    (exponentialPowerScorePolynomial k).coeff d = if d = k then 1 else 0 := by
  rw [exponentialPowerScorePolynomial, coeff_sub, coeff_sub, coeff_C_mul, coeff_sub]
  simp [coeff_X_pow, coeff_X, coeff_one, show d ≠ 0 by omega, show 1 ≠ d by omega]

theorem posDef_sphericalPowerMomentCovariance {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : Injective p) (hOrder : ∀ i, 2 ≤ p i) :
    (sphericalPowerMomentCovariance p).PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(posSemidef_sphericalPowerMomentCovariance p).isHermitian, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let P : ℝ[X] := ∑ j, C (v j) * exponentialPowerScorePolynomial (p j)
  have hCoeff : P.coeff (p i) = v i := by
    change (∑ j, C (v j) * exponentialPowerScorePolynomial (p j)).coeff (p i) = v i
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_exponentialPowerScorePolynomial _ _ (hOrder i)]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hn : p i ≠ p j := fun he ↦ hj (hp he).symm
      rw [if_neg hn, mul_zero]
    · simp
  have hP : P ≠ 0 := fun h ↦ hi (by simp [h] at hCoeff; exact hCoeff.symm)
  have he (x : ℝ) : P.eval x = exponentialPowerScoreProjection p v x := by
    change (∑ j, C (v j) * exponentialPowerScorePolynomial (p j)).eval x = _
    simp [eval_finsetSum, exponentialPowerScoreProjection, eval_exponentialPowerScorePolynomial]
  rw [star_trivial, ← integral_exponentialPowerScoreProjection_sq]
  have hI := (memLp_two_iff_integrable_sq
    (continuous_exponentialPowerScoreProjection p v).aestronglyMeasurable).mp
      (memLp_exponentialPowerScoreProjection_two p v)
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (exponentialPowerScoreProjection p v x)) hI).mpr
  have hRoots := finite_setOfPred_isRoot hP
  have hNull : expMeasure 1 {x : ℝ | P.IsRoot x} = 0 := by
    change (volume.withDensity (exponentialPDF 1)) {x | P.IsRoot x} = 0
    exact withDensity_absolutelyContinuous _ _ (hRoots.measure_zero volume)
  have hSupp : support (fun x ↦ exponentialPowerScoreProjection p v x ^ 2) =
      {x : ℝ | P.IsRoot x}ᶜ := by
    ext x
    simp [mem_support, IsRoot, he]
  rw [hSupp, measure_compl hRoots.measurableSet (measure_ne_top _ _), hNull, measure_univ, tsub_zero]
  exact zero_lt_one

end NHBandPoisson
