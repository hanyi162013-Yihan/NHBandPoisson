module

public import NHBandPoisson.DensityNormalization
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Exponential changes of a density transfer to normalized measures with
the exact ratio of the two partition functions. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 4300000 in
theorem normalizedDensityMeasure_tilted_of_slice_factor
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (D : Z × X → ℝ≥0∞) (hD : Measurable D) (a : X) (z₀ z : Z)
    (hP₀ : densityPartition μ D z₀ ≠ 0) (hP₀Top : densityPartition μ D z₀ ≠ ⊤)
    (hP : densityPartition μ D z ≠ 0) (hPTop : densityPartition μ D z ≠ ⊤)
    (c : ℝ) (H : X → ℝ) (hH : Measurable H)
    (hFactor : ∀ x, D (z,x) = ENNReal.ofReal (Real.exp c) *
      (D (z₀,x) * ENNReal.ofReal (Real.exp (H x)))) :
    Integrable (fun x ↦ Real.exp (H x)) (normalizedDensityMeasure μ D a z₀) ∧
    ENNReal.ofReal (∫ x, Real.exp (H x) ∂normalizedDensityMeasure μ D a z₀) =
      ((densityPartition μ D z₀)⁻¹ * (ENNReal.ofReal (Real.exp c))⁻¹) * densityPartition μ D z ∧
    normalizedDensityMeasure μ D a z = (normalizedDensityMeasure μ D a z₀).tilted H := by
  let P₀ := densityPartition μ D z₀
  let P := densityPartition μ D z
  let C := ENNReal.ofReal (Real.exp c)
  let F₀ (x : X) := D (z₀,x)
  let F (x : X) := D (z,x)
  let E (x : X) := ENNReal.ofReal (Real.exp (H x))
  let ν₀ := normalizedDensityMeasure μ D a z₀
  let q := P₀⁻¹*C⁻¹
  have hF₀ : Measurable F₀ := hD.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F := hD.comp (measurable_const.prodMk measurable_id)
  have hExp : Measurable (fun x ↦ Real.exp (H x)) := Real.measurable_exp.comp hH
  have hE : Measurable E := ENNReal.measurable_ofReal.comp hExp
  have hC₀ : C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hCTop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq₀ : q ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hP₀Top) (ENNReal.inv_ne_zero.mpr hCTop)
  have hqTop : q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hP₀) (ENNReal.inv_ne_top.mpr hC₀)
  have hSlice : F₀ * E = C⁻¹ • F := by
    funext x
    change F₀ x * E x = C⁻¹ * F x
    rw [show F x = C * (F₀ x * E x) from hFactor x,
      ENNReal.inv_mul_cancel_left hC₀ hCTop]
  have hν₀ : ν₀ = P₀⁻¹ • μ.withDensity F₀ := by
    simp only [ν₀, normalizedDensityMeasure, ite_eq_right hP₀]
    rfl
  have hMoment : (∫⁻ x, E x ∂ν₀) = q * P := by
    rw [hν₀, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul μ hF₀ hE, hSlice]
    change P₀⁻¹ * (∫⁻ x, C⁻¹ * F x ∂μ) = q * P
    rw [lintegral_const_mul _ hF, ← mul_assoc]
    rfl
  have hNonneg : 0 ≤ᵐ[ν₀] fun x ↦ Real.exp (H x) :=
    ae_of_all _ (fun _ ↦ Real.exp_nonneg _)
  have hInt : Integrable (fun x ↦ Real.exp (H x)) ν₀ :=
    ⟨hExp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hNonneg).mpr
      (by change (∫⁻ x, E x ∂ν₀) < ⊤; rw [hMoment]; exact ENNReal.mul_lt_top hqTop.lt_top hPTop.lt_top)⟩
  let T := ∫ x, Real.exp (H x) ∂ν₀
  have hT : ENNReal.ofReal T = q * P := (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).trans hMoment
  have hTPos : 0 < T := ENNReal.ofReal_ne_zero_iff.mp (hT.trans_ne (mul_ne_zero hq₀ hP))
  refine ⟨hInt, hT, ?_⟩
  have hTilt : ν₀.tilted H = (ENNReal.ofReal T)⁻¹ • ν₀.withDensity E := by
    unfold Measure.tilted
    change ν₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (H x)/T)) = _
    simp_rw [ENNReal.ofReal_div_of_pos hTPos, div_eq_mul_inv, mul_comm _ (ENNReal.ofReal T)⁻¹]
    exact withDensity_smul _ hE
  have hWithDensity : ν₀.withDensity E = q • μ.withDensity F := by
    rw [hν₀, withDensity_smul_measure, ← withDensity_mul μ hF₀ hE, hSlice,
      withDensity_smul _ hF, smul_smul]
  have hConstant : (q*P)⁻¹ * q = P⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hq₀) (Or.inl hqTop)]
    calc
      q⁻¹*P⁻¹*q = P⁻¹*(q⁻¹*q) := by ac_rfl
      _ = P⁻¹ := by rw [ENNReal.inv_mul_cancel hq₀ hqTop, mul_one]
  rw [hTilt, hT, hWithDensity, smul_smul, hConstant, normalizedDensityMeasure, ite_eq_right hP]

end NHBandPoisson

