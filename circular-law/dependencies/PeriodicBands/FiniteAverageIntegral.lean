module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Integrating a finite auxiliary randomization

The finite average is an explicit weighted sum, so sectionwise integrability
suffices for Fubini and does not require an unproved interchange of integrals.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finite_average_integrable {S Ω : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (ν : Measure S) [IsFiniteMeasure ν] (μ : Measure Ω) (F : S → Ω → ℝ)
    (hF : ∀ s, Integrable (F s) μ) : Integrable (fun x => ∫ s, F s x ∂ν) μ := by
  have hDiscrete (x : Ω) : Integrable (fun s => F s x) ν :=
    (MemLp.of_discrete (p := (1 : ENNReal))).integrable (by norm_num)
  have hEq : (fun x => ∫ s, F s x ∂ν) = fun x => ∑ s, ν.real {s} * F s x := by
    funext x
    simp only [integral_fintype (hDiscrete x), smul_eq_mul]
  rw [hEq]
  exact integrable_finsetSum _ (fun s _ => (hF s).const_mul _)

theorem integral_finite_average_comm {S Ω : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (ν : Measure S) [IsFiniteMeasure ν] (μ : Measure Ω) (F : S → Ω → ℝ)
    (hF : ∀ s, Integrable (F s) μ) :
    (∫ x, ∫ s, F s x ∂ν ∂μ) = ∫ s, ∫ x, F s x ∂μ ∂ν := by
  have hDiscrete (f : S → ℝ) : Integrable f ν :=
    (MemLp.of_discrete (p := (1 : ENNReal))).integrable (by norm_num)
  simp_rw [integral_fintype (hDiscrete _), smul_eq_mul]
  rw [integral_finsetSum _ (fun s _ => (hF s).const_mul _)]
  simp only [integral_const_mul]

end PeriodicBands
