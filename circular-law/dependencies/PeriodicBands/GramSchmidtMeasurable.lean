module

public import PeriodicBands.GramSchmidtResidualProjection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! # Chronological Gaussian residual factors are measurable before determinant integration -/

@[expose] public section
noncomputable section
open InnerProductSpace MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem gramSchmidt_measurable {n : ℕ} (i : Fin n) :
    Measurable (fun v : Fin n → E => gramSchmidt ℂ v i) := by
  have hAll : ∀ k : ℕ, ∀ i : Fin n, i.val = k → Measurable (fun v : Fin n → E => gramSchmidt ℂ v i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      have hEq : (fun v : Fin n → E => gramSchmidt ℂ v i) = fun v => v i -
          ∑ j ∈ Finset.Iio i, (inner ℂ (gramSchmidt ℂ v j) (v i) /
            ((‖gramSchmidt ℂ v j‖ ^ 2 : ℝ) : ℂ)) • gramSchmidt ℂ v j := by
        funext v
        rw [gramSchmidt_def]
        simp only [Submodule.starProjection_singleton]
        rfl
      rw [hEq]
      apply (measurable_pi_apply i).sub
      apply Finset.measurable_sum
      intro j hj
      have hGj : Measurable (fun v : Fin n → E => gramSchmidt ℂ v j) :=
        ih j.val (by have hlt := Finset.mem_Iio.mp hj; omega) j rfl
      fun_prop
  exact hAll i.val i rfl

theorem gramSchmidt_inverse_norm_product_measurable {n : ℕ} :
    Measurable (fun v : Fin n → E => ∏ i, ‖gramSchmidt ℂ v i‖⁻¹) := by
  apply Finset.measurable_prod
  intro i hi
  exact (gramSchmidt_measurable i).norm.inv

theorem gramSchmidt_causal {n : ℕ} (v w : Fin n → E) (i : Fin n)
    (hPast : ∀ j ≤ i, v j = w j) : gramSchmidt ℂ v i = gramSchmidt ℂ w i := by
  have hImage : v '' Set.Iio i = w '' Set.Iio i := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, (hPast j hj.le).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, hPast j hj.le⟩
  have hSpan : pastVectorSpan v i = pastVectorSpan w i := congrArg (Submodule.span ℂ) hImage
  rw [gramSchmidt_eq_past_projection, gramSchmidt_eq_past_projection, hSpan, hPast i le_rfl]

end PeriodicBands
