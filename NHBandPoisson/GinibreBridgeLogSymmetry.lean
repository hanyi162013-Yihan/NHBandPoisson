module

public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Inversion symmetry of a step density gives sign symmetry of its
Hermitian logarithm. The proof applies to the clipped logarithm. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem measurePreserving_ginibreStep_inv {p : U → ℝ≥0∞}
    (hp : Measurable p) (he : ∀ u, p u⁻¹ = p u) :
    let η := (complexUnitaryHaar (Fin k)).withDensity p
    MeasurePreserving (Inv.inv : U → U) η η := by
  let μ := complexUnitaryHaar (Fin k)
  let η := μ.withDensity p
  have hI := measurePreserving_inv_complexUnitaryHaar (I:=Fin k)
  refine ⟨hI.measurable,Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hI.measurable]
  change (∫⁻ u, (f ∘ Inv.inv) u ∂η) = ∫⁻ u, f u ∂η
  rw [lintegral_withDensity_eq_lintegral_mul _ hp (hf.comp hI.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hp hf]
  have hEq : (p*(f ∘ Inv.inv)) = fun u ↦ (p*f) u⁻¹ := by
    funext u
    simp only [Pi.mul_apply,Function.comp_apply,he]
  rw [hEq]
  exact hI.lintegral_comp (hp.mul hf)

theorem measurePreserving_ginibreStepLog_neg
    {p : U → ℝ≥0∞} (hp : Measurable p) (he : ∀ u, p u⁻¹ = p u)
    (ζ : U → M) (hζ : Measurable ζ) (hOdd : ∀ u, ζ u⁻¹ = -ζ u) :
    let ρ := ((complexUnitaryHaar (Fin k)).withDensity p).map ζ
    MeasurePreserving (fun A : M ↦ -A) ρ ρ := by
  let η := (complexUnitaryHaar (Fin k)).withDensity p
  let ρ := η.map ζ
  let T (A : M) := -A
  have hT : Measurable T := Measurable.of_eval_matrix T fun _ _ ↦ Matrix.measurable_apply.neg
  have hI : MeasurePreserving (Inv.inv : U → U) η η := measurePreserving_ginibreStep_inv hp he
  have hEq : T ∘ ζ = ζ ∘ Inv.inv := funext fun u ↦ (hOdd u).symm
  refine ⟨hT,?_⟩
  change ρ.map T = ρ
  rw [show ρ = η.map ζ by rfl,Measure.map_map hT hζ,hEq,← Measure.map_map hζ hI.measurable,hI.map_eq]

end NHBandPoisson
