module

public import PeriodicBands.LogCutoffFailureBudget

/-! # Compare two quantities around a common center, paying L2 only on the union failure -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem common_center_absolute_difference {x y H a : ℝ}
    (hX : H - a ≤ x) (hY : H - a ≤ y) :
    |x - y| ≤ a + max 0 (x - H) + max 0 (y - H) := by
  rw [abs_le]
  constructor <;> linarith [le_max_left 0 (x - H), le_max_right 0 (x - H),
    le_max_left 0 (y - H), le_max_right 0 (y - H)]

theorem common_center_integral_comparison {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x y H a : Ω → ℝ)
    (hx : Integrable x μ) (hy : Integrable y μ) (ha : Integrable a μ)
    (hRx : Integrable (fun q => max 0 (x q - H q)) μ)
    (hRy : Integrable (fun q => max 0 (y q - H q)) μ)
    (ha0 : ∀ q, 0 ≤ a q) {E : Set Ω} (hE : MeasurableSet E)
    (hGood : ∀ᵐ q ∂μ, q ∉ E → H q - a q ≤ x q ∧ H q - a q ≤ y q) :
    (∫ q, |x q - y q| ∂μ) ≤ (∫ q, a q ∂μ) +
      (∫ q, max 0 (x q - H q) ∂μ) + (∫ q, max 0 (y q - H q) ∂μ) +
      ∫ q, E.indicator (fun q => |x q - y q|) q ∂μ := by
  have hf : Integrable (fun q => |x q - y q|) μ := (hx.sub hy).abs
  have hPoint : ∀ᵐ q ∂μ, |x q - y q| ≤
      E.indicator (fun q => |x q - y q|) q + a q + max 0 (x q - H q) + max 0 (y q - H q) := by
    filter_upwards [hGood] with q hq
    by_cases hqE : q ∈ E
    · rw [Set.indicator_of_mem hqE]
      linarith [ha0 q, le_max_left 0 (x q - H q), le_max_left 0 (y q - H q)]
    · rw [Set.indicator_of_notMem hqE, zero_add]
      exact common_center_absolute_difference (hq hqE).1 (hq hqE).2
  have hEa : Integrable (fun q => E.indicator (fun q => |x q - y q|) q + a q) μ := (hf.indicator hE).add ha
  have hEax : Integrable (fun q => E.indicator (fun q => |x q - y q|) q + a q + max 0 (x q - H q)) μ := hEa.add hRx
  have hi := integral_mono_ae hf (hEax.add hRy) hPoint
  simp only [Pi.add_apply] at hi
  rw [integral_add hEax hRy, integral_add hEa hRx, integral_add (hf.indicator hE) ha] at hi
  linarith

theorem common_center_comparison_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x y H a : Ω → ℝ)
    (hx : Integrable x μ) (hy : Integrable y μ) (ha : Integrable a μ)
    (hRx : Integrable (fun q => max 0 (x q - H q)) μ)
    (hRy : Integrable (fun q => max 0 (y q - H q)) μ)
    (ha0 : ∀ q, 0 ≤ a q) (hL2 : Integrable (fun q => |x q - y q| ^ 2) μ)
    {E : Set Ω} (hE : MeasurableSet E) {p Q : ℝ} (hp : μ.real E ≤ p)
    (hQ : (∫ q, |x q - y q| ^ 2 ∂μ) ≤ Q)
    (hGood : ∀ᵐ q ∂μ, q ∉ E → H q - a q ≤ x q ∧ H q - a q ≤ y q) :
    (∫ q, |x q - y q| ∂μ) ≤ (∫ q, a q ∂μ) +
      (∫ q, max 0 (x q - H q) ∂μ) + (∫ q, max 0 (y q - H q) ∂μ) + Real.sqrt (p * Q) := by
  have hf : Integrable (fun q => |x q - y q|) μ := (hx.sub hy).abs
  have hBad := integral_failed_event_le_sqrt μ hf (fun q => abs_nonneg _) hL2 hE hp hQ
  have h := common_center_integral_comparison μ x y H a hx hy ha hRx hRy ha0 hE hGood
  linarith

end PeriodicBands
