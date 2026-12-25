module

public import NHBandPoisson.GinibreHeatWeylReal
public import NHBandPoisson.GinibreCentralApproximateIdentity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Principal eigenangle squares and the Hilbert–Schmidt distance to
the identity are uniformly comparable on the whole principal cube. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary F
local notation "H" => complexUnitaryHaar F
local notation "ω" => Measure.pi (fun _ : F ↦ (AddCircle.haarAddCircle : Measure A))

theorem lintegral_ginibreUnitaryHaar_class_function (f : U → ℝ≥0∞) (hf : Measurable f)
    (hClass : ∀ u v : U, f (u*v*u⁻¹)=f v) :
    (∫⁻ u : U, f u ∂H) =
      (k.factorial:ℝ≥0∞)⁻¹*∫⁻ x : F → A, ENNReal.ofReal (ginibreCircularWeylWeight x)*
        f (ginibreAngleDiagonalUnitary x) ∂ω := by
  let g (p : (F → A) × U) := f (ginibreUnitaryAngleOrbit p.1 p.2)
  have hg : Measurable g := hf.comp continuous_ginibreUnitaryAngleOrbit.measurable
  have h : (∫⁻ u : U, f u ∂H) = ∫⁻ x : F → A, f (ginibreAngleDiagonalUnitary x) ∂ginibreCircularWeylLaw k := by
    rw [← ginibreUnitaryWeylOrbitalLaw_eq_haar,ginibreUnitaryWeylOrbitalLaw,
      lintegral_map hf continuous_ginibreUnitaryAngleOrbit.measurable]
    change (∫⁻ p, g p ∂(ginibreCircularWeylLaw k).prod H)=_
    rw [lintegral_prod g hg.aemeasurable]
    simp_rw [g,ginibreUnitaryAngleOrbit,hClass,lintegral_const,measure_univ,mul_one]
  rw [h,ginibreCircularWeylLaw,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun x : F → A ↦ f (ginibreAngleDiagonalUnitary x))
      continuous_ginibreCircularWeylWeight.measurable.ennreal_ofReal
      (hf.comp continuous_ginibreAngleDiagonalUnitary.measurable),smul_eq_mul]
  rfl

theorem ginibreAngularStepEnergy_diagonal (θ : F → ℝ) :
    ginibreAngularStepEnergy (ginibreAngleDiagonalUnitary (fun i ↦ (θ i:A))) =
      ∑ i : F, ‖Complex.exp (Complex.I*(θ i:ℂ))-1‖^2 := by
  let a (i : F) := Complex.exp (Complex.I*(θ i:ℂ))
  have h (i : F) : (AddCircle.toCircle (θ i:A):ℂ)=a i := by
    rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul,Circle.coe_exp,mul_comm]
  have hD : (ginibreAngleDiagonalUnitary (fun i ↦ (θ i:A))).val-(1:Matrix F F ℂ) =
      Matrix.diagonal (fun i ↦ a i-1) := by
    change Matrix.diagonal (fun i ↦ (AddCircle.toCircle (θ i:A):ℂ))-1=_
    simp_rw [h]
    rw [← Matrix.diagonal_one,← Matrix.diagonal_sub]
  rw [ginibreAngularStepEnergy,hD,ginibreHilbertSchmidtSq_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hij
    rw [Matrix.diagonal_apply_ne' _ hij,norm_zero,zero_pow (by omega)]
  · simp

theorem ginibreComplexExp_chord_sq_bounds (θ : ℝ) (hθ : |θ|≤Real.pi) :
    4/Real.pi^2*θ^2 ≤ ‖Complex.exp (Complex.I*(θ:ℂ))-1‖^2 ∧
    ‖Complex.exp (Complex.I*(θ:ℂ))-1‖^2 ≤ θ^2 := by
  constructor
  · have he : ‖Complex.exp (Complex.I*(θ:ℂ))-1‖^2=2*(1-Real.cos θ) := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,sq_abs,mul_pow]
      rw [Real.sin_sq_eq_half_sub]
      ring_nf
    rw [he]
    have h := Real.cos_le_one_sub_mul_cos_sq hθ
    ring_nf at h ⊢
    linarith
  · simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ)) 2

theorem ginibreAngularStepEnergy_principal_bounds (θ : F → ℝ) (hθ : ∀ i, |θ i|≤Real.pi) :
    4/Real.pi^2*(∑ i : F, (θ i)^2) ≤
      ginibreAngularStepEnergy (ginibreAngleDiagonalUnitary (fun i ↦ (θ i:A))) ∧
      ginibreAngularStepEnergy (ginibreAngleDiagonalUnitary (fun i ↦ (θ i:A))) ≤
        ∑ i : F, (θ i)^2 := by
  rw [ginibreAngularStepEnergy_diagonal,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ ↦ (ginibreComplexExp_chord_sq_bounds (θ i) (hθ i)).1),
    Finset.sum_le_sum (fun i _ ↦ (ginibreComplexExp_chord_sq_bounds (θ i) (hθ i)).2)⟩

end NHBandPoisson
