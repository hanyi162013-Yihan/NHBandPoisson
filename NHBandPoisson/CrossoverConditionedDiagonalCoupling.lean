module

public import NHBandPoisson.CrossoverDiagonalSiteMoments
public import NHBandPoisson.CrossoverFreeGaussianRingEndpoint
public import NHBandPoisson.GaussianProductSquareSumBound

/-! Removing the constant mode of the unrestricted cyclic Gaussian
gives the exact free diagonal bridge with a bounded total standardized
squared coupling error. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "E[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

def crossoverCoupledFreeDiagonal {n : ℕ} (z : E[n]) : Fin n → ℝ :=
  ringFreeIncrements ((addRingMeanEquiv n).symm z).1

theorem measurable_crossoverCoupledFreeDiagonal (n : ℕ) :
    Measurable (crossoverCoupledFreeDiagonal (n := n)) :=
  continuous_ringFreeIncrements.measurable.comp (addRingMeanEquiv n).symm.continuous.measurable.fst

theorem map_crossoverCoupledFreeDiagonal_eq_freeLaw (n : ℕ) (q W : ℝ) :
    (quadraticRingReferenceGaussian q W (n + 1)).map (crossoverCoupledFreeDiagonal (n := n)) =
      ginibreScalarTangentFreeLaw n q W := by
  unfold crossoverCoupledFreeDiagonal ginibreScalarTangentFreeLaw quadraticRingGaussianIncrementLaw
  change (quadraticRingReferenceGaussian q W (n + 1)).map
    (ringFreeIncrements ∘ (Prod.fst ∘ (addRingMeanEquiv n).symm)) =
    ((quadraticRingReferenceGaussian q W (n + 1)).map
      (Prod.fst ∘ (addRingMeanEquiv n).symm)).map ringFreeIncrements
  exact (Measure.map_map continuous_ringFreeIncrements.measurable
    (addRingMeanEquiv n).symm.continuous.measurable.fst).symm

theorem crossoverCoupledFreeDiagonal_sub (n : ℕ) (z : E[n]) (i : Fin (n + 1)) :
    z i - crossoverScalarFullIncrements (crossoverCoupledFreeDiagonal z) i =
      quadraticOpenEndpointSum n z / (n + 1 : ℝ) := by
  unfold crossoverCoupledFreeDiagonal
  rw [crossoverScalarFullIncrements_ringFreeIncrements, addRingMeanEquiv_symm_fst]
  simp only [quadraticRingCenteredIncrement, quadraticOpenEndpointSum_apply, Nat.cast_add, Nat.cast_one]
  ring

theorem width_mul_sum_integral_sq_crossoverCoupledFreeDiagonal
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hW : 0 < W) (n : ℕ) :
    W * (∑ i : Fin (n + 1), ∫ z : E[n],
      (z i - crossoverScalarFullIncrements (crossoverCoupledFreeDiagonal z) i) ^ 2
      ∂quadraticRingReferenceGaussian q W (n + 1)) = 3 / (2 * (1 - q)) := by
  simp_rw [crossoverCoupledFreeDiagonal_sub, div_pow, div_eq_mul_inv, integral_mul_const]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  let v := (3 * ((n + 1 : ℕ) : ℝ) / (2 * W * (1 - q))).toNNReal
  have hL : 0 < (n + 1 : ℝ) := by positivity
  have hq1 : 0 < 1 - q := by linarith
  have hV : (3 * ((n + 1 : ℕ) : ℝ) / (2 * W * (1 - q))) ≥ 0 := by positivity
  have hRead : (∫ z : E[n], (quadraticOpenEndpointSum n z) ^ 2
      ∂quadraticRingReferenceGaussian q W (n + 1)) = v := by
    rw [← integral_map_of_stronglyMeasurable (quadraticOpenEndpointSum n).continuous.measurable
      (f := fun r : ℝ ↦ r ^ 2) (continuous_id.pow 2).stronglyMeasurable,
      map_quadraticRingReferenceGaussian_endpoint hq hδ hδ' hBulk hW,
      integral_sq_gaussianReal_zero]
  rw [hRead]
  unfold v
  rw [Real.coe_toNNReal _ hV, Nat.cast_add, Nat.cast_one]
  field_simp

end NHBandPoisson
