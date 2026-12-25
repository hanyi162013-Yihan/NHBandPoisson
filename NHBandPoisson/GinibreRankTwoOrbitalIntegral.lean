module

public import NHBandPoisson.GinibreOrbitalDiagonal
public import NHBandPoisson.GinibreRankTwoHaarEntry
public import NHBandPoisson.GinibrePairCorrelation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The two-point microscopic orbital factor, including the collision. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

theorem integral_ginibreOrbitalInsertion_two (z : Fin 2 → ℂ) :
    (∫ u, ginibreOrbitalInsertion (Matrix.diagonal z) u ∂complexUnitaryHaar (Fin 2)) =
      if z 0=z 1 then 1 else (((1-Real.exp (-‖z 0-z 1‖^2))/‖z 0-z 1‖^2:ℝ):ℂ) := by
  let d : ℝ := ‖z 0-z 1‖^2
  let f (t : ℝ) := Complex.exp (-(1-(t:ℂ))*(d:ℂ))
  let g (u : ComplexUnitary (Fin 2)) := ‖u.val 0 0‖^2
  have hVal : Continuous (fun u : ComplexUnitary (Fin 2) ↦ u.val) := continuous_subtype_val
  have hg : Measurable g := by
    let e : Fin 2 → ℂ := Pi.single 0 1
    have hC := (continuous_apply (0:Fin 2)).comp (hVal.matrix_mulVec (B:=fun _ ↦ e) continuous_const)
    have hEq : (fun u : ComplexUnitary (Fin 2) ↦ ‖(u.val *ᵥ e) 0‖)^2 = g := by
      funext u
      change ‖(u.val *ᵥ e) 0‖^2 = _
      simp [g,e]
    rw [← hEq]
    exact (hC.norm.pow 2).measurable
  have hf : Continuous f := by unfold f; fun_prop
  have hG (u : ComplexUnitary (Fin 2)) : ginibreOrbitalInsertion (Matrix.diagonal z) u=f (g u) := by
    rw [ginibreOrbitalInsertion,ginibreOrbitalExponent_two]
    simp only [f,g,d,Complex.ofReal_sub,Complex.ofReal_one]
  simp_rw [hG]
  rw [← integral_map hg.aemeasurable hf.measurable.aestronglyMeasurable,
    show (complexUnitaryHaar (Fin 2)).map g=uniformUnitLevelMeasure from
      map_ginibreHaarTwo_entrySq_uniform,uniformUnitLevelMeasure,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  by_cases he : z 0=z 1
  · simp [f,d,he]
  · rw [ite_eq_right he]
    have hd : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)))
    have hF (t : ℝ) : f t=Complex.exp (-(d:ℂ))*Complex.exp ((d:ℂ)*(t:ℂ)) := by
      rw [← Complex.exp_add]
      unfold f
      congr 1
      ring
    simp_rw [hF]
    rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex hd]
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero]
    rw [← mul_div_assoc,mul_sub,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
    change (1-Complex.exp (-(d:ℂ)))/(d:ℂ)=_
    simp only [← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_one,
       ← Complex.ofReal_sub,← Complex.ofReal_div,d]

theorem integral_ginibreOrbitalInsertion_two_eq_divided (z : Fin 2 → ℂ) :
    (∫ u, ginibreOrbitalInsertion (Matrix.diagonal z) u ∂complexUnitaryHaar (Fin 2)) =
      (Real.pi^2*ginibreDividedPairDensity z:ℝ) := by
  rw [integral_ginibreOrbitalInsertion_two]
  by_cases h : z 0=z 1
  · rw [ite_eq_left h,ginibreDividedPairDensity_at_collision z h,mul_inv_cancel₀ (by positivity)]
    norm_num
  · rw [ite_eq_right h]
    have hSq : ‖z 0-z 1‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    apply congrArg Complex.ofReal
    rw [ginibreDividedPairDensity,dslope_of_ne _ hSq,slope_def_field,sub_zero,neg_zero,
      Real.exp_zero,sub_self,sub_zero]
    field_simp

end NHBandPoisson
