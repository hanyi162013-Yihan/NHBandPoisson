module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! Integer moments of a nonnegative law are integrals of its tails
against the derivative of the corresponding monomial. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem intervalIntegral_natSucc_mul_pow (k : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t, ((k:ℝ)+1)*s^k) = t^(k+1) := by
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero k),sub_zero]
  field_simp [show (k:ℝ)+1 ≠ 0 by positivity]

set_option maxHeartbeats 3900000 in
theorem integrable_and_integral_pow_eq_weighted_tail (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ x) (k : ℕ) (hInt : Integrable (fun x : ℝ ↦ x^(k+1)) μ) :
    IntegrableOn (fun t : ℝ ↦ ((k:ℝ)+1)*t^k*μ.real (Ioi t)) (Ioi 0) ∧
    (∫ x : ℝ, x^(k+1) ∂μ) = ∫ t in Ioi (0:ℝ), ((k:ℝ)+1)*t^k*μ.real (Ioi t) := by
  let ν := volume.restrict (Ioi (0:ℝ))
  let w (t : ℝ) := ((k:ℝ)+1)*t^k
  let F (t : ℝ) := w t*μ.real (Ioi t)
  let A (t : ℝ) := μ (Ioi t)*ENNReal.ofReal (w t)
  have hw (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t := by unfold w; positivity
  have hwC : Continuous w := (continuous_id.pow k).const_mul _
  have hwInt (t : ℝ) (_ : 0 < t) : IntervalIntegrable w volume 0 t := hwC.intervalIntegrable _ _
  have hW₀ : ∀ᵐ t ∂ν, 0 ≤ w t := (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono
    fun t ht ↦ hw t (show 0 < t from ht).le
  have hW (t : ℝ) : (∫ s in (0:ℝ)..t, w s) = t^(k+1) :=
    intervalIntegral_natSucc_mul_pow k t
  have hL := lintegral_comp_eq_lintegral_meas_lt_mul μ hNonneg measurable_id.aemeasurable hwInt hW₀
  simp_rw [hW] at hL
  change (∫⁻ x : ℝ, ENNReal.ofReal (x^(k+1)) ∂μ) = ∫⁻ t, A t ∂ν at hL
  have hA : Measurable A :=
    (show Antitone (fun t : ℝ ↦ μ (Ioi t)) from
      fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)).measurable.mul
      (ENNReal.measurable_ofReal.comp hwC.measurable)
  have hTop : (∫⁻ t, A t ∂ν) ≠ ⊤ := by rw [← hL]; exact hInt.lintegral_lt_top.ne
  have hEq : (fun t ↦ (A t).toReal) =ᵐ[ν] F := by
    filter_upwards [hW₀] with t ht
    unfold A F
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht,mul_comm]
    rfl
  have hD : Integrable F ν := (integrable_toReal_of_lintegral_ne_top hA.aemeasurable hTop).congr hEq
  have hD₀ : ∀ᵐ t ∂ν, 0 ≤ F t := hW₀.mono fun _ ht ↦ mul_nonneg ht measureReal_nonneg
  have hP : ∀ᵐ x ∂μ, 0 ≤ x^(k+1) := hNonneg.mono fun _ hx ↦ pow_nonneg hx _
  refine ⟨hD,?_⟩
  change (∫ x : ℝ, x^(k+1) ∂μ) = ∫ t, F t ∂ν
  rw [integral_eq_lintegral_of_nonneg_ae hP hInt.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hD₀ hD.aestronglyMeasurable,hL]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hEq] with t ht
  rw [← ht,ENNReal.ofReal_toReal]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top

end NHBandPoisson
