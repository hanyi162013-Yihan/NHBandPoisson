module

public import NHBandPoisson.GinibreCayleyMeasurable
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The Cayley density defines a left-invariant measure on the whole unitary group. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (F × F → ℝ)

theorem ginibreCayleyCoordinateTranslation_differentiableAt (u : U) (x : V)
    (hx : x ∈ ginibreCayleyTranslationDomain u) :
    DifferentiableAt ℝ (ginibreCayleyCoordinateTranslation u) x := by
  let H := ginibreHermitianCoordinateMap k x
  have hH : H.IsHermitian := by
    dsimp only [H]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  have h := ((hasFDerivAt_ginibreCayleyTranslation u H hH hx).restrictScalars ℝ).differentiableAt
  have hComp : DifferentiableAt ℝ
      (ginibreCayleyTranslation u ∘ ginibreHermitianCoordinateMap k) x :=
    h.comp x (ginibreHermitianCoordinateMap k).differentiableAt
  exact (ginibreHermitianCoordinateReadout k).differentiableAt.comp x hComp

theorem ginibreCayleyCoordinateTranslation_fderiv_det (u : U) (x : V) :
    (fderiv ℝ (ginibreCayleyCoordinateTranslation u) x).det =
      (ginibreCayleyTranslationJacobian u x).det := by
  change (fderiv ℝ (ginibreCayleyCoordinateTranslation u) x).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix']
  congr 1

theorem ginibreCayleyCoordinateDensity_translation (u : U) (x : V)
    (hx : x ∈ ginibreCayleyTranslationDomain u) :
    ENNReal.ofReal |(fderiv ℝ (ginibreCayleyCoordinateTranslation u) x).det| *
      ginibreCayleyCoordinateDensity (ginibreCayleyCoordinateTranslation u x) =
      ginibreCayleyCoordinateDensity x := by
  let H := ginibreHermitianCoordinateMap k x
  have hH : H.IsHermitian := by
    dsimp only [H]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  have hT := ginibreCayleyTranslation_isHermitian u H hH hx
  have hReconstruct : ginibreHermitianCoordinateMap k (ginibreCayleyCoordinateTranslation u x) =
      ginibreCayleyTranslation u H :=
    ginibreHermitianCoordinateMap_readout_of_isHermitian _ hT
  unfold ginibreCayleyCoordinateDensity
  rw [hReconstruct,ginibreCayleyCoordinateTranslation_fderiv_det,mul_comm,
    ← ENNReal.ofReal_mul (by unfold ginibreCayleyDensity; positivity),
    ginibreCayleyDensity_mul_abs_det_translation u x hx]

theorem lintegral_ginibreCayleyCoordinateTranslation (u : U) (g : V → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, g (ginibreCayleyCoordinateTranslation u x) ∂ginibreCayleyCoordinateMeasure k) =
      ∫⁻ x, g x ∂ginibreCayleyCoordinateMeasure k := by
  let f := ginibreCayleyCoordinateTranslation u
  let ρ := ginibreCayleyCoordinateDensity (k:=k)
  let G (x : V) := ρ x*g x
  let s := ginibreCayleyTranslationDomain u
  have hs : MeasurableSet s := (isOpen_ginibreCayleyTranslationDomain u).measurableSet
  have hRestr (w : U) : (volume : Measure V).restrict (ginibreCayleyTranslationDomain w)=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (volume_ginibreCayleyTranslationDomain_compl w))
  have hCov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure V)
    (s:=s) (f:=f) (f':=fun x ↦ fderiv ℝ f x) hs
    (fun x hx ↦ (ginibreCayleyCoordinateTranslation_differentiableAt u x hx).hasFDerivAt.hasFDerivWithinAt)
    (ginibreCayleyCoordinateTranslation_injOn u) G
  change (∫⁻ x in ginibreCayleyCoordinateTranslation u '' ginibreCayleyTranslationDomain u, G x) =
    ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * G (f x) at hCov
  rw [ginibreCayleyCoordinateTranslation_image_domain,hRestr u⁻¹] at hCov
  unfold ginibreCayleyCoordinateMeasure
  change (∫⁻ x, (g ∘ f) x ∂volume.withDensity ρ)=∫⁻ x, g x ∂volume.withDensity ρ
  rw [lintegral_withDensity_eq_lintegral_mul volume measurable_ginibreCayleyCoordinateDensity
      (hg.comp (measurable_ginibreCayleyCoordinateTranslation u)),
    lintegral_withDensity_eq_lintegral_mul volume measurable_ginibreCayleyCoordinateDensity hg]
  change (∫⁻ x, ρ x*g (f x))=∫⁻ x, G x
  calc
    _ = ∫⁻ x in s, ρ x*g (f x) := by rw [hRestr u]
    _ = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * G (f x) := by
      apply setLIntegral_congr_fun hs
      intro x hx
      dsimp only [G]
      rw [← mul_assoc,ginibreCayleyCoordinateDensity_translation u x hx]
    _ = _ := hCov.symm

theorem ginibreCayleyUnitaryMeasure_isMulLeftInvariant (k₀ : ℕ) :
    Measure.IsMulLeftInvariant (ginibreCayleyUnitaryMeasure k₀) where
  map_mul_left_eq_self u := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    let C := @ginibreCayleyCoordinateUnitary k₀
    let μ := ginibreCayleyCoordinateMeasure k₀
    let f := ginibreCayleyCoordinateTranslation u
    have hC := measurable_ginibreCayleyCoordinateUnitary (k:=k₀)
    have hMul : Measurable fun t : ComplexUnitary (Fin k₀) ↦ u*t := measurable_const.mul measurable_id
    rw [lintegral_map hg hMul]
    change (∫⁻ t, g (u*t) ∂Measure.map C μ)=∫⁻ t, g t ∂Measure.map C μ
    change (∫⁻ t, (g ∘ fun t ↦ u*t) t ∂Measure.map C μ)=∫⁻ t, g t ∂Measure.map C μ
    rw [lintegral_map (hg.comp hMul) hC,lintegral_map hg hC]
    calc
      _ = ∫⁻ x, g (C (f x)) ∂μ := by
        apply lintegral_congr_ae
        have hVol : ∀ᵐ x ∂volume, x ∈ ginibreCayleyTranslationDomain u :=
          ae_iff.mpr (volume_ginibreCayleyTranslationDomain_compl u)
        have hAC : μ ≪ (volume : Measure (Fin k₀ × Fin k₀ → ℝ)) :=
          withDensity_absolutelyContinuous _ _
        filter_upwards [hVol.filter_mono hAC.ae_le] with x hx
        exact congrArg g (ginibreCayleyCoordinateUnitary_translation u x hx).symm
      _ = _ := lintegral_ginibreCayleyCoordinateTranslation u (fun x ↦ g (C x)) (hg.comp hC)

end NHBandPoisson
