module

public import NHBandPoisson.KernelThetaDensity
public import NHBandPoisson.SchurFlagDeterminantBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The flat quadratic Schur cost separates into the prescribed
diagonal and independent complex Gaussian strict upper entries. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem lintegral_ginibreComplexGaussian_scaled {a : ℝ} (ha : 0 < a) :
    (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-a*‖z‖^2))) = ENNReal.ofReal (Real.pi/a) := by
  let f (t : ℝ) := Real.exp (-a*t)
  have hf : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t)) := by unfold f; fun_prop
  change (∫⁻ z : ℂ, ENNReal.ofReal (f (‖z‖^2))) = _
  rw [lintegral_complex_norm_sq hf, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0) (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  rw [show (∫ t in Ioi (0:ℝ), f t) = a⁻¹ from by
    unfold f
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha),mul_zero,Real.exp_zero]
    field_simp [ha.ne']]
  rw [← ENNReal.ofReal_mul Real.pi_pos.le,div_eq_mul_inv]

theorem lintegral_ginibreComplexPiGaussian_scaled (I : Type*) [Fintype I] {a : ℝ} (ha : 0 < a) :
    (∫⁻ x : I → ℂ, ENNReal.ofReal (Real.exp (-a*∑ j, ‖x j‖^2))) =
      (ENNReal.ofReal (Real.pi/a))^(Fintype.card I) := by
  let f (z : ℂ) := ENNReal.ofReal (Real.exp (-a*‖z‖^2))
  have hf : Measurable f := by unfold f; fun_prop
  have he (x : I → ℂ) : ENNReal.ofReal (Real.exp (-a*∑ j, ‖x j‖^2)) = ∏ j, f (x j) := by
    unfold f
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,Finset.mul_sum]
  simp_rw [he]
  rw [lintegral_pi_prod (fun _ ↦ f) (fun _ ↦ hf)]
  simp only [f,lintegral_ginibreComplexGaussian_scaled ha,Finset.prod_const,Finset.card_univ]

variable {k : ℕ}
local notation "F" => Fin k
local notation "T" => FlagLowerEntry k

theorem trace_re_ginibreUpperOfSpectral_energy (z : F → ℂ) (v : T → ℂ) :
    ((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re =
      (∑ i, ‖z i‖^2)+∑ p, ‖v p‖^2 := by
  let A := schurFlagUpperOfSpectral z v
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
  unfold directionLengthSq
  rw [Fintype.sum_sigma]
  let g (i j : F) := ‖A i j‖^2
  have h (i : F) : (∑ j : F, g i j) = ‖z i‖^2 + ∑ j : {j : F // i < j}, ‖v ⟨i,j⟩‖^2 := by
    have hDiag : g i i=‖z i‖^2 := by simp [g,A]
    have hL : (∑ j : {j : F // i < j}, g i j.val)=
        ∑ j : {j : F // i < j}, ‖v ⟨i,j⟩‖^2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖A i j.val‖^2 = _
      rw [show A i j.val=v ⟨i,j⟩ from schurFlagUpperOfSpectral_strict z v ⟨i,j⟩]
    have hR : (∑ j : {j : F // ¬i < j}, g i j.val)=‖z i‖^2 := by
      let p : {j : F // ¬i < j} := ⟨i,lt_irrefl _⟩
      rw [Finset.sum_eq_single p]
      · exact hDiag
      · intro j _ hj
        have hne : j.val ≠ i := fun he ↦ hj (Subtype.ext he)
        have hlt : j.val < i := lt_of_le_of_ne (le_of_not_gt j.property) hne
        change ‖(schurFlagUpperOfSpectral z v) i j.val‖^2=_
        rw [schurFlagUpperOfSpectral_isUpperTriangular z v hlt,norm_zero]
        norm_num
      · simp
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : F ↦ i < j) (g i),hL,hR,add_comm]
  change (∑ i : F, ∑ j : F, g i j) = _
  simp only [h,Finset.sum_add_distrib]

theorem lintegral_ginibreSchurUpper_flatGaussian (z : F → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-a*
      ((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re))) =
      ENNReal.ofReal (Real.exp (-a*∑ j, ‖z j‖^2))*(ENNReal.ofReal (Real.pi/a))^(Fintype.card T) := by
  let f (v : T → ℂ) := ENNReal.ofReal (Real.exp (-a*∑ j, ‖v j‖^2))
  have hf : Measurable f := by unfold f; fun_prop
  simp_rw [trace_re_ginibreUpperOfSpectral_energy,mul_add,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ hf,lintegral_ginibreComplexPiGaussian_scaled T ha]

theorem lintegral_ginibreSchurUpper_quadratic_sandwich
    (z : F → ℂ) (X : (T → ℂ) → ℝ) {a b D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hLower : ∀ v, a*((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re ≤ X v)
    (hUpper : ∀ v, X v ≤ b*((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re+D) :
    let Z := ∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-X v))
    ENNReal.ofReal (Real.exp (-b*∑ j, ‖z j‖^2-D))*(ENNReal.ofReal (Real.pi/b))^(Fintype.card T) ≤ Z ∧
      Z ≤ ENNReal.ofReal (Real.exp (-a*∑ j, ‖z j‖^2))*(ENNReal.ofReal (Real.pi/a))^(Fintype.card T) := by
  intro Z
  constructor
  · let f (v : T → ℂ) := ENNReal.ofReal (Real.exp (-b*∑ j, ‖v j‖^2))
    have hf : Measurable f := by unfold f; fun_prop
    rw [← lintegral_ginibreComplexPiGaussian_scaled T hb,← lintegral_const_mul _ hf]
    refine lintegral_mono fun v ↦ ?_
    unfold f
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := hUpper v
    rw [trace_re_ginibreUpperOfSpectral_energy,mul_add] at h
    linarith only [h]
  · rw [← lintegral_ginibreSchurUpper_flatGaussian z ha]
    exact lintegral_mono (fun v ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (hLower v))))

end NHBandPoisson
