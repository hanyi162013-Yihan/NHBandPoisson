module

public import NHBandPoisson.CrossoverSourceCompactLogTube
public import NHBandPoisson.GinibreCyclicChartInverseMap

/-! The actual nonlinear angular chart inherits the moving heat-log
tube through its uniform geometric memory bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem tendsto_measureReal_crossoverSourceCompact_decodedMaxLog
    (k : ℕ) {T b A : ℝ} (hT : 0 < T) (hb : 0 ≤ b) (hb' : b < 1) (hA : 0 ≤ A)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) {C : ℝ} (hC : 0 ≤ C)
    (hMom : ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 40 η ∧ eLpNorm ζ 40 η ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    let L j := 1 + l j
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) := (finRotate (L j + 1)).symm
    ∀ ξ : ∀ j, (Fin (L j+1) → G[k]) → Fin (L j+1) → M[k],
    (∀ j x i, ‖ξ j x i‖ ≤ A * ginibreGeometricMemory (p j) b (fun v ↦ ‖ζ (x v)‖) i) →
    Tendsto (fun j ↦ (ν j).real
      {x | ∃ i, (A / (1-b)) * crossoverCompactMovingLogRadius (t j) < ‖ξ j x i‖}) atTop (𝓝 0) := by
  intro L ν p ξ hMem
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  have hProb := tendsto_measureReal_crossoverSourceCompact_maxLog_of_moment k hT l t ht ht₀ hTime ζ hζ hC hMom
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_) hProb
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_contra h
  have hζ' (v : Fin (L j + 1)) : ‖ζ (x v)‖ ≤ crossoverCompactMovingLogRadius (t j) :=
    le_of_not_gt fun hv ↦ h ⟨v,hv⟩
  obtain ⟨i, hi⟩ := hx
  have hMaj := ginibreGeometricMemory_le_const (p j) hb hb' (fun v ↦ ‖ζ (x v)‖)
    (fun _ ↦ norm_nonneg _) hζ' i
  have hξ := (hMem j x i).trans (mul_le_mul_of_nonneg_left hMaj hA)
  apply (not_lt_of_ge hξ)
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using hi

end NHBandPoisson
