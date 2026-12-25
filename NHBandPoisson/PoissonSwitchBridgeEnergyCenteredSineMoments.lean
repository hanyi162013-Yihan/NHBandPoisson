module

public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderVariance
public import NHBandPoisson.IndependentCenteredFourthMoment
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Each squared sine coordinate, centered by its mean, is a
variance-scaled copy of a centered standard Gaussian square. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def standardGaussianCenteredSquareFourthMoment : ℝ :=
  ∫ x, (x^2-1)^4 ∂gaussianReal 0 1

theorem standardGaussianCenteredSquareFourthMoment_nonneg :
    0 ≤ standardGaussianCenteredSquareFourthMoment := integral_nonneg (fun _ ↦ by positivity)

theorem memLp_four_gaussianReal_centered_square :
    MemLp (fun x : ℝ ↦ x^2-1) 4 (gaussianReal 0 1) := by
  have h₈ : MemLp (id : ℝ → ℝ) 8 (gaussianReal 0 1) := memLp_id_gaussianReal 8
  have h := h₈.norm_rpow_div 2
  have he : (8:ℝ≥0∞)/2 = 4 := by
    calc
      _ = ENNReal.ofReal ((8:ℝ)/2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ))]
        norm_num
      _ = _ := by norm_num
  rw [he] at h
  have h₄ : MemLp (fun x : ℝ ↦ x^2) 4 (gaussianReal 0 1) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, id_eq, sq_abs] using h
  exact h₄.sub (memLp_const (1:ℝ))

theorem memLp_four_and_centered_sine_moments (k : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let v := poissonSwitchBridgeSineVariance k
    let D (f : C(unitInterval, ℝ)) := (unitIntervalSineCoordinate k f)^2-v
    MemLp D 4 μ ∧ (∫ f, D f ∂μ) = 0 ∧ (∫ f, (D f)^2 ∂μ) = 2*v^2 ∧
      (∫ f, (D f)^4 ∂μ) = standardGaussianCenteredSquareFourthMoment * v^4 := by
  intro μ v D
  let Z := poissonSwitchBridgeStandardSineCoordinate k
  have hZ : Measurable Z := measurable_poissonSwitchBridgeStandardSineCoordinate k
  have hν : MeasurePreserving Z μ (gaussianReal 0 1) :=
    ⟨hZ,map_poissonSwitchBridgeStandardSineCoordinate k⟩
  have hV : 0 < v := poissonSwitchBridgeSineVariance_pos k
  have hE (f : C(unitInterval, ℝ)) : D f = v*((Z f)^2-1) := by
    unfold D Z poissonSwitchBridgeStandardSineCoordinate
    rw [mul_pow, inv_pow, Real.sq_sqrt hV.le]
    change _ = v*(v⁻¹*(unitIntervalSineCoordinate k f)^2-1)
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul,mul_one]
  have hD : MemLp D 4 μ := by
    have h := (memLp_four_gaussianReal_centered_square.comp_measurePreserving hν).const_mul v
    exact (memLp_congr_ae (ae_of_all _ fun f ↦ (hE f).symm)).mp h
  obtain ⟨hI,hMean⟩ := integrable_sq_and_integral_poissonSwitchBridgeSineCoordinate k
  obtain ⟨h₂,hVar⟩ := memLp_two_and_variance_poissonSwitchBridgeSineCoordinate_sq k
  refine ⟨hD, ?_, ?_, ?_⟩
  · change (∫ f, (unitIntervalSineCoordinate k f)^2-v ∂μ) = 0
    rw [integral_sub hI (integrable_const v), integral_const, probReal_univ, one_smul, hMean]
    exact sub_self _
  · rw [variance_eq_integral h₂.aemeasurable, hMean] at hVar
    exact hVar
  · have hT : Measurable (fun x : ℝ ↦ (x^2-1)^4) := by fun_prop
    have he (f : C(unitInterval, ℝ)) : (D f)^4 = v^4*((Z f)^2-1)^4 := by rw [hE,mul_pow]
    simp_rw [he, integral_const_mul]
    change v^4*(∫ f, (fun x : ℝ ↦ (x^2-1)^4) (Z f) ∂μ) = _
    rw [← integral_map hZ.aemeasurable hT.aestronglyMeasurable, hν.map_eq,
      standardGaussianCenteredSquareFourthMoment, mul_comm]

end NHBandPoisson.PlanarPoissonSample
