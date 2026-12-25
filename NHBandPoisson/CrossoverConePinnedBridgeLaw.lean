module

public import NHBandPoisson.CrossoverConeHeatLawIdentification
public import NHBandPoisson.CrossoverCholeskyEndpointBridge

/-! The normalized endpoint kernel is the all-rank weighted bridge
at the identity. The diagonal drift leaves the normalized pinned law unchanged. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

theorem crossoverCholeskyEndpointDensityKernel_eq_mass_smul_bridge {T : ℝ}
    (hT : 0<T) (v : ℕ → ℝ) (k : ℕ) (p : Y[k]) :
    let K := crossoverCholeskyEndpointDensityKernel hT v k p
    K = K univ • (crossoverCholeskyEndpointBridge hT v k p : Measure X[k+1]) := by
  intro K
  let μ := crossoverCholeskyEndpointFiniteMeasure hT v k p
  have h := congrArg (fun ν : FiniteMeasure X[k+1] ↦ (ν : Measure X[k+1])) μ.self_eq_mass_smul_normalize
  change (μ : Measure X[k+1]) = (μ.mass : ℝ≥0∞) • (μ.normalize : Measure X[k+1]) at h
  rw [FiniteMeasure.ennreal_mass] at h
  exact h

theorem toMeasure_crossoverCholeskyEndpointBridge_zero {T : ℝ}
    (hT : 0<T) (v : ℕ → ℝ) (k : ℕ) :
    (crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k) : Measure X[k+1]) =
      crossoverWeightedCholeskyState hT k := by
  let p := crossoverCholeskyEndpointZero k
  let K := crossoverCholeskyEndpointDensityKernel hT v k p
  let d := crossoverCholeskyEndpointReturnFactor T v k
  let μ := crossoverWeightedCholeskyState hT k
  let Q := (crossoverCholeskyEndpointBridge hT v k p : Measure X[k+1])
  have hK : K = d • μ := crossoverCholeskyEndpointDensityKernel_zero hT v k
  have hMass : K univ = d := by
    rw [hK,Measure.smul_apply,smul_eq_mul,crossoverWeightedCholeskyState_mass_one hT k,mul_one]
  have hd : d ≠ 0 := hMass ▸ (crossoverCholeskyEndpointDensityKernel_mass_pos hT v k p).ne'
  have hd' : d ≠ ⊤ := hMass ▸ (measure_ne_top (crossoverCholeskyEndpointFiniteMeasure hT v k p : Measure X[k+1]) univ)
  have hQ : K = d • Q := by
    have H := crossoverCholeskyEndpointDensityKernel_eq_mass_smul_bridge hT v k p
    change K = K univ • Q at H
    rwa [hMass] at H
  have h := congrArg (fun ν : Measure X[k+1] ↦ d⁻¹ • ν) (hQ.symm.trans hK)
  change d⁻¹ • (d • Q) = d⁻¹ • (d • μ) at h
  rw [smul_smul,smul_smul,ENNReal.inv_mul_cancel hd hd',one_smul,one_smul] at h
  exact h

def crossoverPinnedWeylConeBridgeLaw {T : ℝ} (hT : 0<T) (k : ℕ) : ProbabilityMeasure P[k+1] :=
  let μ := crossoverWeightedCholeskyState hT k
  let F := crossoverCholeskyConeReadout (k+1)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverWeightedCholeskyState hT k
  ⟨μ.map F, (Measure.isProbabilityMeasure_map_iff
    (continuous_crossoverCholeskyConeReadout (k+1)).measurable.aemeasurable).mpr inferInstance⟩

theorem toMeasure_crossoverPinnedWeylConeBridgeLaw {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure P[k+1]) =
      (crossoverWeightedCholeskyState hT k).map (crossoverCholeskyConeReadout (k+1)) :=
  rfl

theorem crossoverPinnedWeylConeBridgeLaw_eq_endpointBridge {T : ℝ}
    (hT : 0<T) (v : ℕ → ℝ) (k : ℕ) :
    crossoverPinnedWeylConeBridgeLaw hT k =
      (crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)).map
        (crossoverCholeskyConeReadout (k+1)) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [toMeasure_crossoverPinnedWeylConeBridgeLaw,ProbabilityMeasure.toMeasure_map,
    toMeasure_crossoverCholeskyEndpointBridge_zero]

theorem ae_crossoverPinnedWeylConeBridgeLaw_loop {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∀ᵐ p ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure P[k+1]),
      p 0 = (1:M[k+1]) ∧ p 1 = (1:M[k+1]) := by
  rw [toMeasure_crossoverPinnedWeylConeBridgeLaw]
  exact ae_crossoverWeightedCholeskyConePath_loop hT k

end NHBandPoisson
