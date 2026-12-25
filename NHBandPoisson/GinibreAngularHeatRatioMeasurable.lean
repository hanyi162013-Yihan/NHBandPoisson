module

public import NHBandPoisson.GinibreAngularHeatDensityRatio

/-! The real logarithmic error can be evaluated as a measurable
observable on the closed heat bridge. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem measurable_ginibreHilbertSchmidtSq :
    Measurable (ginibreHilbertSchmidtSq (k:=k)) := by
  change Measurable (fun A : M ↦ ginibreHilbertSchmidtSq A)
  simp only [ginibreHilbertSchmidtSq_eq_sum]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i:=i) (j:=j)).norm).pow_const _

set_option maxHeartbeats 1500000 in
theorem measurable_ginibreAngularHeatRealError
    {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] (k₀ : ℕ) (τ d : ℝ)
    (J : Ω → ℝ) (S : Ω → ℂ)
    (z : Ω → I → Matrix (Fin k₀) (Fin k₀) ℂ) (u : Ω → I → ComplexUnitary (Fin k₀))
    (hJ : Measurable J) (hS : Measurable S) (hz : Measurable z) (hu : Measurable u) :
    Measurable (fun x ↦ ginibreAngularHeatRealError τ d (J x) (S x) (z x) (u x)) := by
  have hHS (i : I) : Measurable (fun x ↦ ginibreHilbertSchmidtSq (z x i)) :=
    measurable_ginibreHilbertSchmidtSq.comp (measurable_pi_iff.mp hz i)
  have hHeat (i : I) : Measurable (fun x ↦ ginibreUnitaryHeatReal k₀ τ (u x i)) :=
    (continuous_ginibreUnitaryHeatReal k₀ τ).measurable.comp (measurable_pi_iff.mp hu i)
  have hLog (i : I) : Measurable (fun x ↦ ginibreAngularHeatLogRatio k₀ τ (z x i) (u x i)) := by
    apply Real.measurable_log.comp
    exact (hHeat i).div (((hHS i).neg.div_const _).exp.const_mul _)
  exact ((Complex.continuous_re.measurable.comp hS).add
    ((Finset.measurable_sum _ fun i _ ↦ hHS i).div_const _)).sub
    (Real.measurable_log.comp (hJ.div_const _)) |>.sub (Finset.measurable_sum _ fun i _ ↦ hLog i)

end NHBandPoisson
