module

public import PeriodicBands.IndependentMinimum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

/-- A polynomial upper tail gives every strictly smaller positive moment. -/
theorem fractional_moment_of_real_polynomial_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {a b C : ℝ} (hb : 0 < b) (hba : b < a) (hC : 0 ≤ C)
    (hTail : ∀ t : ℝ, 1 ≤ t → μ {x | t ≤ f x} ≤ ENNReal.ofReal (C * t ^ (-a))) :
    (∫⁻ x, ENNReal.ofReal (f x ^ b) ∂μ) < ⊤ := by
  have hNear : IntegrableOn (fun t : ℝ => t ^ (b - 1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hFar : IntegrableOn (fun t : ℝ => C * t ^ (b - 1 - a)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : b - 1 - a < -1) zero_lt_one).const_mul C
  let g : ℝ → ℝ := fun t => (Ioo (0 : ℝ) 1).indicator (fun t => t ^ (b - 1)) t +
    (Ioi (1 : ℝ)).indicator (fun t => C * t ^ (b - 1 - a)) t
  have hg : Integrable g (volume : Measure ℝ) :=
    hNear.integrable_indicator measurableSet_Ioo |>.add (hFar.integrable_indicator measurableSet_Ioi)
  have hDom : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (b - 1)) ≤ ENNReal.ofReal (g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 1)] with t ht ht1
    change 0 < t at ht
    by_cases htNear : t < 1
    · have hNearMem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, htNear⟩
      have hFarNot : t ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi]; linarith
      dsimp only [g]
      rw [Set.indicator_of_mem hNearMem, Set.indicator_of_notMem hFarNot, add_zero]
      have hμ : μ {x | t ≤ f x} ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      calc
        _ ≤ 1 * ENNReal.ofReal (t ^ (b - 1)) := by gcongr
        _ = _ := one_mul _
    · have htFar : 1 < t := lt_of_le_of_ne (le_of_not_gt htNear) (Ne.symm ht1)
      have hFarMem : t ∈ Ioi (1 : ℝ) := htFar
      have hNearNot : t ∉ Ioo (0 : ℝ) 1 := by simp [htNear]
      dsimp only [g]
      rw [Set.indicator_of_notMem hNearNot, Set.indicator_of_mem hFarMem, zero_add]
      calc
        _ ≤ ENNReal.ofReal (C * t ^ (-a)) * ENNReal.ofReal (t ^ (b - 1)) := by
          gcongr
          exact hTail t htFar.le
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg ht.le _))]
          congr 1
          rw [mul_assoc, ← Real.rpow_add ht]
          congr 2
          ring
  have hgi : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t)) < ⊤ :=
    (lintegral_ofReal_le_lintegral_enorm g).trans_lt hg.restrict.hasFiniteIntegral
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ hf0) hf.aemeasurable hb]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_ae hDom).trans_lt hgi)

end PeriodicBands
