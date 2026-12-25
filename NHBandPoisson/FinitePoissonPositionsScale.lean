module

public import NHBandPoisson.FinitePlanarPoissonLaw

/-! Scaling a finite Poisson intensity by a positive constant changes
the count rate and preserves the normalized location distribution. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson.FinitePlanarPoisson

theorem positions_nnreal_smul (σ : Measure ℂ) [IsFiniteMeasure σ]
    {a : ℝ≥0} (ha : 0<a) :
    positions (a • σ)=positions σ := by
  classical
  have hScalar : (a:ℝ≥0∞)≠0 := by exact_mod_cast ha.ne'
  have hApply (U : Set ℂ) : (a • σ) U=(a:ℝ≥0∞)*σ U := by
    rw [Measure.smul_apply]
    rfl
  by_cases hσ : σ univ=0
  · simp only [positions,hApply,hσ,mul_zero,ite_eq_left]
  · have hN : (a • σ) univ≠0 := by rw [hApply]; exact mul_ne_zero hScalar hσ
    rw [positions,ite_eq_right hN,positions,ite_eq_right hσ]
    ext U hU
    rw [hApply univ]
    simp only [Measure.smul_apply]
    change ((a:ℝ≥0∞)*σ univ)⁻¹*((a:ℝ≥0∞)*σ U)=(σ univ)⁻¹*σ U
    calc
      _=((a:ℝ≥0∞)⁻¹*(a:ℝ≥0∞))*((σ univ)⁻¹*σ U) := by
        rw [ENNReal.mul_inv (Or.inl hScalar) (Or.inl ENNReal.coe_ne_top)]
        ac_rfl
      _=_ := by rw [ENNReal.inv_mul_cancel hScalar ENNReal.coe_ne_top,one_mul]

theorem rate_nnreal_smul (σ : Measure ℂ) (a : ℝ≥0) :
    rate (a • σ)=a*rate σ := by
  change ((a • σ) univ).toNNReal = a*(σ univ).toNNReal
  rw [Measure.smul_apply]
  change ((a:ℝ≥0∞)*σ univ).toNNReal=_
  rw [ENNReal.toNNReal_mul]
  rfl

end NHBandPoisson.FinitePlanarPoisson
