module

public import NHBandPoisson.UnitExponentialScoreCLT
public import NHBandPoisson.WeightedGaussianSums

/-! Square-root normalization preserves the centered score's variance
for every positive finite sample size. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem unitExpScoreLinearFluctuation_eq_weighted (f : ℝ → ℝ) (W : ℕ) :
    unitExpScoreLinearFluctuation f W =
      weightedProductSum (fun _ : Fin W ↦ (Real.sqrt (W : ℝ))⁻¹) f := by
  funext x
  unfold unitExpScoreLinearFluctuation weightedProductSum
  rw [Finset.mul_sum]

theorem memLp_unitExpScoreLinearFluctuation_two (f : ℝ → ℝ) (W : ℕ)
    (hLp : MemLp f 2 (expMeasure 1)) :
    MemLp (unitExpScoreLinearFluctuation f W) 2 (unitExpSample W) := by
  rw [unitExpScoreLinearFluctuation_eq_weighted]
  exact memLp_weightedProductSum_two (expMeasure 1) _ hLp

theorem integral_unitExpScoreLinearFluctuation_sq (f : ℝ → ℝ) {W : ℕ} (hW : 0 < W)
    (hLp : MemLp f 2 (expMeasure 1)) (hMean : (∫ x, f x ∂expMeasure 1) = 0) :
    (∫ x, unitExpScoreLinearFluctuation f W x ^ 2 ∂unitExpSample W) = variance f (expMeasure 1) := by
  let μ := unitExpSample W
  let g := unitExpScoreLinearFluctuation f W
  let w : Fin W → ℝ := fun _ ↦ (Real.sqrt (W : ℝ))⁻¹
  have hE : g = weightedProductSum w f := unitExpScoreLinearFluctuation_eq_weighted f W
  have hw : 0 < (W : ℝ) := by exact_mod_cast hW
  have hSum : (∑ i, (w i) ^ 2) = 1 := by
    simp only [w, inv_pow, Real.sq_sqrt hw.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hw.ne'
  have hM : (∫ x, g x ∂μ) = 0 := by
    rw [hE]
    change (∫ x, weightedProductSum w f x ∂Measure.pi (fun _ : Fin W ↦ expMeasure 1)) = 0
    rw [integral_weightedProductSum _ w hLp, hMean, mul_zero]
  have hVar : variance g μ = variance f (expMeasure 1) := by
    rw [hE]
    change variance (weightedProductSum w f) (Measure.pi (fun _ : Fin W ↦ expMeasure 1)) = _
    rw [variance_weightedProductSum _ w hLp, hSum, one_mul]
  rw [variance_eq_sub (memLp_unitExpScoreLinearFluctuation_two f W hLp)] at hVar
  change (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 = _ at hVar
  rwa [hM, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hVar

end NHBandPoisson
