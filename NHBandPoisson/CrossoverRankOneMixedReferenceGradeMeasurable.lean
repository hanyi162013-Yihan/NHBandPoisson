module

public import NHBandPoisson.CrossoverRankOneMixedReferencePolynomial
public import NHBandPoisson.CrossoverRankOneMixedGradeMeasurable
public import NHBandPoisson.CrossoverRankOneNormalFactorMeasurable

/-! The mixed-reference coefficients are measurable before summation. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable {l : ℕ}
local notation "V" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

set_option maxHeartbeats 1500000 in
theorem measurable_coeff_crossoverRankOneMixedReferencePolynomial
    (hL : 3≤l+1) (ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) (p : ℕ) :
    Measurable (fun v : V ↦ (crossoverRankOneMixedReferencePolynomial ρ k a z m v).coeff p) := by
  have hb := measurable_crossoverRankOneMixedReferencePositive (l:=l) k a
  have hx := measurable_crossoverRankOneMixedReferenceFreePositive (l:=l) k a
  have hy := measurable_crossoverRankOneMixedReferenceAngular (l:=l) k z m
  have hD := measurable_crossoverRankOneRegularSiteEdge hL a hb hy
    ((measurable_crossoverRankOneFiniteRegularMean k z).comp hy)
  simp only [crossoverRankOneMixedReferencePolynomial,Polynomial.coeff_C_mul]
  exact (measurable_crossoverRankOneMixedCutLikelihood ρ k a z m).mul
    (measurable_coeff_crossoverRankOneFlatSourcePolynomial hx hy hD _ _ p)

end NHBandPoisson
