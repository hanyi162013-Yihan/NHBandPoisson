module

public import NHBandPoisson.PoissonLawDilation
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The real Jacobian of a common dilation of complex coordinates. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

theorem volume_map_complexTuple_smul (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (volume : Measure (Fin k → ℂ)).map (fun z : Fin k → ℂ ↦ s • z) =
      ENNReal.ofReal ((s^(2*k))⁻¹) • volume := by
  have hDim : Module.finrank ℝ (Fin k → ℂ) = 2*k := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,Nat.mul_comm]
  rw [Measure.map_addHaar_smul _ hs.ne',hDim,abs_of_nonneg (by positivity)]

theorem lintegral_complexTuple_smul (k : ℕ) {s : ℝ} (hs : 0 < s)
    {f : (Fin k → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (s • z)) = ENNReal.ofReal ((s^(2*k))⁻¹) * ∫⁻ z, f z := by
  rw [← lintegral_map hf (measurable_const_smul s),volume_map_complexTuple_smul k hs,
    lintegral_smul_measure,smul_eq_mul]

end NHBandPoisson
