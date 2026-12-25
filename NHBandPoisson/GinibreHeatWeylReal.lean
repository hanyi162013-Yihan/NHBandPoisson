module

public import NHBandPoisson.GinibreWeylCharacterOrthogonality
public import NHBandPoisson.GinibreUnitaryHeatLocal

/-! Real class functions integrate against the squared circular
Vandermonde and product probability circle Haar. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary F
local notation "H" => complexUnitaryHaar F
local notation "ω" => Measure.pi (fun _ : F ↦ (AddCircle.haarAddCircle : Measure A))

theorem exists_ginibrePrincipalAngles (x : F → A) :
    ∃ θ : F → ℝ, (∀ i, |θ i|≤Real.pi) ∧ (fun i : F ↦ (θ i:A))=x := by
  let θ (i : F) := Complex.arg (AddCircle.toCircle (x i):ℂ)
  refine ⟨θ,fun i ↦ abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,?_⟩
  funext i
  have h : Function.Injective (AddCircle.toCircle : A → Circle) :=
    AddCircle.injective_toCircle (by positivity)
  apply h
  rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul]
  exact Circle.exp_arg _

theorem integral_ginibreUnitaryHaar_class_function_real (f : U → ℝ) (hf : Continuous f)
    (hClass : ∀ u v : U, f (u*v*u⁻¹)=f v) :
    (∫ u : U, f u ∂H) =
      (k.factorial:ℝ)⁻¹*∫ x : F → A, ginibreCircularWeylWeight x*f (ginibreAngleDiagonalUnitary x) ∂ω := by
  have h := integral_ginibreUnitaryHaar_class_function (fun u ↦ (f u:ℂ))
    (Complex.continuous_ofReal.comp hf) (fun u v ↦ congrArg Complex.ofReal (hClass u v))
  rw [ginibreCircularWeylLaw,integral_smul_measure] at h
  have hW : Measurable (fun x : F → A ↦ ENNReal.ofReal (ginibreCircularWeylWeight x)) :=
    continuous_ginibreCircularWeylWeight.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hW (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
  have hA (x : F → A) :
      (ENNReal.ofReal (ginibreCircularWeylWeight x)).toReal •
        (f (ginibreAngleDiagonalUnitary x):ℂ) =
          ((ginibreCircularWeylWeight x*f (ginibreAngleDiagonalUnitary x):ℝ):ℂ) := by
    rw [ENNReal.toReal_ofReal (show 0≤ginibreCircularWeylWeight x from sq_nonneg _),
      Complex.real_smul,Complex.ofReal_mul]
  simp_rw [hA] at h
  rw [integral_complex_ofReal,integral_complex_ofReal,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Complex.real_smul,← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

end NHBandPoisson
