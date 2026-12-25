module

public import NHBandPoisson.GibbsCoordinateContraction
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Lebesgue change of variables for contraction of one complex coordinate. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

theorem measurable_phaseScaleCoordinate {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) : Measurable (fun p : ℝ × (I → ℂ) ↦ phaseScaleCoordinate i p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j=i
  · subst j
    simp only [phaseScaleCoordinate,Function.update_self]
    exact (Complex.continuous_ofReal.measurable.comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)
  · simp only [phaseScaleCoordinate,Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_snd

theorem lintegral_phaseScaleCoordinate {n : ℕ} (i : Fin (n+1)) {s : ℝ} (hs : 0<s)
    {F : (Fin (n+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, F (phaseScaleCoordinate i s g))=ENNReal.ofReal ((s^2)⁻¹)*(∫⁻ g, F g) := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) i
  let μ := (volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))
  have hE : MeasurePreserving E (volume : Measure (Fin (n+1) → ℂ)) μ :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ (volume : Measure ℂ)) i
  let H (p : ℂ × (Fin n → ℂ)) := F (E.symm p)
  have hH : Measurable H := hF.comp E.symm.measurable
  have hCoord (p : ℂ × (Fin n → ℂ)) :
      phaseScaleCoordinate i s (E.symm p)=E.symm ((s:ℂ)*p.1,p.2) := by
    apply E.injective
    rw [MeasurableEquiv.apply_symm_apply]
    have hπ : (E (E.symm p)).1=p.1 := congrArg Prod.fst (E.apply_symm_apply p)
    have hπ' : (E (E.symm p)).2=p.2 := congrArg Prod.snd (E.apply_symm_apply p)
    apply Prod.ext
    · change phaseScaleCoordinate i s (E.symm p) i=(s:ℂ)*p.1
      rw [phaseScaleCoordinate,Function.update_self]
      exact congrArg ((s:ℂ)*·) hπ
    · funext j
      change phaseScaleCoordinate i s (E.symm p) (i.succAbove j)=p.2 j
      rw [phaseScaleCoordinate,Function.update_of_ne (Fin.succAbove_ne _ _)]
      exact congrFun hπ' j
  have hsF : Measurable (fun g ↦ F (phaseScaleCoordinate i s g)) :=
    hF.comp ((measurable_phaseScaleCoordinate i).comp (measurable_const.prodMk measurable_id))
  rw [← hE.symm.lintegral_comp hsF,← hE.symm.lintegral_comp hF]
  simp_rw [hCoord]
  change (∫⁻ p, H ((s:ℂ)*p.1,p.2) ∂μ)=ENNReal.ofReal ((s^2)⁻¹)*(∫⁻ p, H p ∂μ)
  have hMeas : Measurable (fun p : ℂ × (Fin n → ℂ) ↦ H ((s:ℂ)*p.1,p.2)) :=
    hH.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  let G (z : ℂ) := ∫⁻ x : Fin n → ℂ, H (z,x)
  have hG : Measurable G := hH.lintegral_prod_right'
  rw [lintegral_prod _ hMeas.aemeasurable,lintegral_prod _ hH.aemeasurable]
  change (∫⁻ z, G (s • z))=ENNReal.ofReal ((s^2)⁻¹)*(∫⁻ z, G z)
  have hMap := map_addHaar_smul (volume : Measure ℂ) hs.ne'
  rw [Complex.finrank_real_complex,abs_of_nonneg (by positivity : 0≤(s^2)⁻¹)] at hMap
  rw [← lintegral_map hG (measurable_const_smul s),hMap,lintegral_smul_measure,smul_eq_mul]

end NHBandPoisson
