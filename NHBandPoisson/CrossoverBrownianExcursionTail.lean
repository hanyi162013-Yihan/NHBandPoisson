module

public import NHBandPoisson.CrossoverBrownianFreeScale
public import NHBandPoisson.CrossoverCholeskyDiagonalIntervalRescaling
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Uniform Gaussian tails for the running maximum of a rebased piece
of the real Brownian driver. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem exists_measureReal_crossoverBrownianFreeDriver_norm_ge_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ}, 0<T → ∀ {r : ℝ}, 0≤r →
      (crossoverBrownianFreeDriverLaw T : Measure P).real {f | r≤‖f‖} ≤
        C*Real.exp (-c*r^2/T) := by
  let μ : Measure P := crossoverBrownianFreeDriverLaw 1
  let : IsGaussian μ := isGaussian_crossoverBrownianFreeDriverLaw 1
  obtain ⟨c,hc,hI⟩ := IsGaussian.exists_integrable_exp_sq μ
  let F (f : P) := Real.exp (c*‖f‖^2)
  let C := ∫ f,F f ∂μ
  have hC : 0≤C := integral_nonneg fun f ↦ Real.exp_nonneg _
  have hBase {r : ℝ} (hr : 0≤r) : μ.real {f | r≤‖f‖} ≤ C*Real.exp (-c*r^2) := by
    have hSub : {f : P | r≤‖f‖} ⊆ {f | Real.exp (c*r^2)≤F f} := by
      intro f hf
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr hf 2) hc.le)
    have hM := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
      (ae_of_all _ fun f ↦ Real.exp_nonneg (c*‖f‖^2)) hI (Real.exp (c*r^2))
    have h := (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (Real.exp_nonneg _)).trans hM
    have hcExp : 0<Real.exp (c*r^2) := Real.exp_pos _
    have hDiv : μ.real {f | r≤‖f‖} ≤ C / Real.exp (c*r^2) :=
      (le_div_iff₀ hcExp).2 (by simpa only [mul_comm (μ.real _) (Real.exp _)] using h)
    have hExp : C / Real.exp (c*r^2)= C * Real.exp (-c*r^2) := by
      rw [show -c*r^2=-(c*r^2) by ring,Real.exp_neg,div_eq_mul_inv]
    exact hDiv.trans_eq hExp
  refine ⟨c,C,hc,hC,?_⟩
  intro T hT r hr
  let S (f : P) := Real.sqrt T • f
  have hS : Measurable S := (continuous_id.const_smul (Real.sqrt T)).measurable
  have hSet : MeasurableSet {f : P | r≤‖f‖} := measurableSet_le measurable_const continuous_norm.measurable
  have hPre : S ⁻¹' {f : P | r≤‖f‖} = {f : P | r/Real.sqrt T≤‖f‖} := by
    ext f
    change r≤‖Real.sqrt T • f‖ ↔ r/Real.sqrt T≤‖f‖
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg T),div_le_iff₀ (Real.sqrt_pos.2 hT),mul_comm]
  rw [crossoverBrownianFreeDriverLaw_scale hT.le,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply hS hSet,hPre,← measureReal_def]
  have h := hBase (div_nonneg hr (Real.sqrt_nonneg T))
  rwa [div_pow,Real.sq_sqrt hT.le,← mul_div_assoc] at h

theorem exists_measureReal_crossoverBrownianFreeDriver_interval_norm_ge_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ}, 0<T →
      ∀ (a b : unitInterval) (hab : a<b) {r : ℝ}, 0≤r →
        (crossoverBrownianFreeDriverLaw T : Measure P).real
          {f | r≤‖crossoverRebasedIntervalPath a (crossoverAffineTime a b hab.le) f‖} ≤
        C*Real.exp (-c*r^2/(T*((b:ℝ)-(a:ℝ)))) := by
  obtain ⟨c,C,hc,hC,hBound⟩ := exists_measureReal_crossoverBrownianFreeDriver_norm_ge_le
  refine ⟨c,C,hc,hC,?_⟩
  intro T hT a b hab r hr
  let L : P →L[ℝ] P := crossoverRebasedIntervalPath a (crossoverAffineTime a b hab.le)
  let μ : Measure P := crossoverBrownianFreeDriverLaw T
  let E : Set P := {f | r≤‖f‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const continuous_norm.measurable
  change μ.real (L ⁻¹' E) ≤ _
  rw [measureReal_def,← Measure.map_apply L.continuous.measurable hE,← measureReal_def]
  have hMap := congrArg ProbabilityMeasure.toMeasure
    (crossoverBrownianFreeDriverLaw_affine_restriction hT.le a b hab.le)
  rw [ProbabilityMeasure.toMeasure_map] at hMap
  change μ.map L = _ at hMap
  rw [hMap]
  exact hBound (mul_pos hT (sub_pos.mpr hab)) hr

end NHBandPoisson
