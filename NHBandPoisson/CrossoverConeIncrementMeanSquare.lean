module

public import NHBandPoisson.CrossoverConeCoupledFactorProducts
public import Mathlib.MeasureTheory.Function.L2Space

/-! Mean and second moment estimates on a paired increment give the
one-step error term needed by the coupled product bound. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NHBandPoisson

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

theorem integral_norm_const_add_sq_of_memLp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : E) (X : Ω → E) (hX : MemLp X 2 μ) :
    (∫ z, ‖d + X z‖^2 ∂μ) = ‖d‖^2 + 2*⟪d,∫ z, X z ∂μ⟫_ℝ + ∫ z, ‖X z‖^2 ∂μ := by
  have hI : Integrable X μ := hX.integrable (by norm_num)
  have hS : Integrable (fun z ↦ ‖X z‖^2) μ := hX.integrable_norm_pow (by decide)
  have hA : Integrable (fun _ : Ω ↦ ‖d‖^2) μ := integrable_const _
  have hB : Integrable (fun z ↦ 2*⟪d,X z⟫_ℝ) μ := (hI.const_inner d).const_mul _
  have hAB : Integrable (fun z ↦ ‖d‖^2 + 2*⟪d,X z⟫_ℝ) μ := hA.add hB
  simp_rw [norm_add_sq_real]
  rw [integral_add hAB hS,integral_add hA hB,integral_const_mul,integral_inner hI]
  simp

set_option maxHeartbeats 2200000 in
theorem integral_norm_paired_linear_increment_add_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : E) (U V : E →L[ℝ] E) (X Y : Ω → E) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {b c δ : ℝ} (hb : 0 ≤ b) (_hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hU : ‖U‖ ≤ ‖d‖) (hV : ‖V‖ ≤ b)
    (hXM : ‖∫ z, X z ∂μ‖ ≤ c) (hYM : ‖∫ z, Y z ∂μ‖ ≤ δ)
    (hXS : (∫ z, ‖X z‖^2 ∂μ) ≤ c) (hYS : (∫ z, ‖Y z‖^2 ∂μ) ≤ δ) :
    (∫ z, ‖d + (U (X z)+V (Y z))‖^2 ∂μ) ≤ (1+4*c+δ)*‖d‖^2+3*δ*b^2 := by
  let Z (z : Ω) := U (X z)+V (Y z)
  have hUX : MemLp (fun z ↦ U (X z)) 2 μ := hX.continuousLinearMap_comp U
  have hVY : MemLp (fun z ↦ V (Y z)) 2 μ := hY.continuousLinearMap_comp V
  have hZ : MemLp Z 2 μ := hUX.add hVY
  have hX₂ : Integrable (fun z ↦ ‖X z‖^2) μ := hX.integrable_norm_pow (by decide)
  have hY₂ : Integrable (fun z ↦ ‖Y z‖^2) μ := hY.integrable_norm_pow (by decide)
  have hZ₂ : Integrable (fun z ↦ ‖Z z‖^2) μ := hZ.integrable_norm_pow (by decide)
  have hX₁ : Integrable X μ := hX.integrable (by norm_num)
  have hY₁ : Integrable Y μ := hY.integrable (by norm_num)
  have hMean : ‖∫ z, Z z ∂μ‖ ≤ ‖d‖*c+b*δ := by
    unfold Z
    rw [integral_add (hUX.integrable (by norm_num)) (hVY.integrable (by norm_num)),
      U.integral_comp_comm hX₁,V.integral_comp_comm hY₁]
    calc
      _ ≤ ‖U (∫ z, X z ∂μ)‖ + ‖V (∫ z, Y z ∂μ)‖ := norm_add_le _ _
      _ ≤ ‖U‖*‖∫ z, X z ∂μ‖ + ‖V‖*‖∫ z, Y z ∂μ‖ :=
        add_le_add (U.le_opNorm _) (V.le_opNorm _)
      _ ≤ _ := by gcongr
  have hPoint (z : Ω) : ‖Z z‖^2 ≤ (2*‖d‖^2)*‖X z‖^2 + (2*b^2)*‖Y z‖^2 := by
    have hN : ‖Z z‖ ≤ ‖d‖*‖X z‖+b*‖Y z‖ := by
      unfold Z
      calc
        _ ≤ ‖U (X z)‖ + ‖V (Y z)‖ := norm_add_le _ _
        _ ≤ ‖U‖*‖X z‖+‖V‖*‖Y z‖ := add_le_add (U.le_opNorm _) (V.le_opNorm _)
        _ ≤ _ := by gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans
      (by nlinarith only [sq_nonneg (‖d‖*‖X z‖-b*‖Y z‖)])
  have hSq : (∫ z, ‖Z z‖^2 ∂μ) ≤ (2*‖d‖^2)*c+(2*b^2)*δ := by
    have h₁ : Integrable (fun z ↦ (2*‖d‖^2)*‖X z‖^2) μ := hX₂.const_mul _
    have h₂ : Integrable (fun z ↦ (2*b^2)*‖Y z‖^2) μ := hY₂.const_mul _
    calc
      _ ≤ (∫ z, (2*‖d‖^2)*‖X z‖^2+(2*b^2)*‖Y z‖^2 ∂μ) := integral_mono hZ₂ (h₁.add h₂) hPoint
      _ = (2*‖d‖^2)*(∫ z, ‖X z‖^2 ∂μ) + (2*b^2)*(∫ z, ‖Y z‖^2 ∂μ) := by
        rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
      _ ≤ _ := by gcongr
  have hCross : ⟪d, ∫ z, Z z ∂μ⟫_ℝ ≤ ‖d‖*(‖d‖*c+b*δ) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hMean (norm_nonneg _))
  have hYoung := mul_nonneg hδ (sq_nonneg (‖d‖-b))
  change (∫ z, ‖d + Z z‖^2 ∂μ) ≤ _
  rw [integral_norm_const_add_sq_of_memLp μ d Z hZ]
  nlinarith only [hCross,hSq,hYoung]

end NHBandPoisson
