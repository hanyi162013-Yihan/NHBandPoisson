module

public import NHBandPoisson.PoissonTranslatedRadialLaw
public import NHBandPoisson.PoissonNearestAtomAt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! An area-preserving planar isometry transports Poisson ranks and
preserves the probability that two centers choose the same nearest atom. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem translatedRadialSpectralPoint_of_isometry
    {T : ℂ → ℂ} (hT : IsProperMap T) (hIso : Isometry T) (a : ℂ) (p q : State)
    (hConfig : PlanarVagueMeasure.mapProper hT (configuration p) = configuration q)
    (hPOrder : StrictMono (fun j ↦ ‖translatedRadialSpectralPoint a p j‖))
    (hPAtoms : (PlanarVagueMeasure.translate a (configuration p)).measure =
      Measure.sum (fun j ↦ Measure.dirac (translatedRadialSpectralPoint a p j)))
    (hQOrder : StrictMono (fun j ↦ ‖translatedRadialSpectralPoint (T a) q j‖))
    (hQAtoms : (PlanarVagueMeasure.translate (T a) (configuration q)).measure =
      Measure.sum (fun j ↦ Measure.dirac (translatedRadialSpectralPoint (T a) q j))) :
    translatedRadialSpectralPoint (T a) q = fun j ↦ T (translatedRadialSpectralPoint a p j + a) - T a := by
  let R (w : ℂ) := T (w + a) - T a
  let v := translatedRadialSpectralPoint a p
  have hR : Measurable R := (hIso.continuous.measurable.comp (measurable_id.add_const a)).sub_const (T a)
  have hNorm w : ‖R w‖ = ‖w‖ := by
    change ‖T (w + a) - T a‖ = _
    rw [← dist_eq_norm, hIso.dist_eq, dist_eq_norm, add_sub_cancel_right]
  have hMap : (PlanarVagueMeasure.translate (T a) (configuration q)).measure =
      ((PlanarVagueMeasure.translate a (configuration p)).measure).map R := by
    rw [← hConfig]
    change ((atoms p).map T).map (fun w : ℂ ↦ w - T a) = ((atoms p).map (fun w : ℂ ↦ w - a)).map R
    have ha : Measurable (fun w : ℂ ↦ w - a) := measurable_id.sub_const a
    have hTa : Measurable (fun w : ℂ ↦ w - T a) := measurable_id.sub_const (T a)
    rw [Measure.map_map hTa hIso.continuous.measurable, Measure.map_map hR ha]
    congr 1
    ext w
    simp [R]
  have hRAtoms : (PlanarVagueMeasure.translate (T a) (configuration q)).measure =
      Measure.sum (fun j ↦ Measure.dirac (R (v j))) := by
    rw [hMap, hPAtoms, Measure.map_sum hR.aemeasurable]
    simp_rw [Measure.map_dirac' hR]
    rfl
  have hROrder : StrictMono (fun j ↦ ‖R (v j)‖) := by
    simp_rw [hNorm]
    exact hPOrder
  exact radialEnumeration_eq_of_same_measure hQOrder hROrder hQAtoms hRAtoms

theorem nearestAtomAt_eq_probability_isometry {T : ℂ → ℂ}
    (hT : IsProperMap T) (hIso : Isometry T) (hMP : MeasurePreserving T volume volume) (a b : ℂ) :
    law.real {p | nearestAtomAt (T a) p = nearestAtomAt (T b) p} =
      law.real {p | nearestAtomAt a p = nearestAtomAt b p} := by
  let U := PlanarVagueMeasure.mapProper hT
  let F := U ∘ configuration
  have hG : Measurable configuration := continuous_configuration.measurable
  have hU : Measurable U := (PlanarVagueMeasure.continuous_mapProper hT).measurable
  have hF : Measurable F := hU.comp hG
  have hMap : law.map F = law.map configuration := by
    rw [← Measure.map_map hU hG]
    exact congrArg (fun p : ProbabilityMeasure PlanarVagueMeasure ↦ (p : Measure PlanarVagueMeasure))
      (unitPlanarPoissonLaw_mapProper_of_measurePreserving hT hMP)
  obtain ⟨P, hSource, hTarget, hGraphs⟩ := exists_exactObservationCoupling law law hF hG hMap
  have hS : MeasurePreserving Prod.fst P law := ⟨measurable_fst, hSource⟩
  have hD : MeasurePreserving Prod.snd P law := ⟨measurable_snd, hTarget⟩
  have hMove (x : ℂ) : ∀ᵐ p ∂P, nearestAtomAt (T x) p.2 = T (nearestAtomAt x p.1) := by
    filter_upwards [hGraphs, hS.quasiMeasurePreserving.ae (ae_translatedRadialSpectralPoint_order_and_atoms x),
      hD.quasiMeasurePreserving.ae (ae_translatedRadialSpectralPoint_order_and_atoms (T x))] with p hp ha hb
    have h := congrFun (translatedRadialSpectralPoint_of_isometry hT hIso x p.1 p.2 hp ha.1 ha.2 hb.1 hb.2) 0
    change translatedRadialSpectralPoint (T x) p.2 0 =
      T (translatedRadialSpectralPoint x p.1 0 + x) - T x at h
    unfold nearestAtomAt
    rw [h, sub_add_cancel]
  let E := {p | nearestAtomAt (T a) p = nearestAtomAt (T b) p}
  let D := {p | nearestAtomAt a p = nearestAtomAt b p}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_nearestAtomAt (T a)) (measurable_nearestAtomAt (T b))
  have hDM : MeasurableSet D := measurableSet_eq_fun (measurable_nearestAtomAt a) (measurable_nearestAtomAt b)
  change law.real E = law.real D
  have hRealE : law.real E = P.real (Prod.snd ⁻¹' E) := by
    rw [← map_measureReal_apply measurable_snd hE, hTarget]
  have hRealD : law.real D = P.real (Prod.fst ⁻¹' D) := by
    rw [← map_measureReal_apply measurable_fst hDM, hSource]
  rw [hRealE, hRealD, measureReal_def, measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [hMove a, hMove b] with p ha hb
  change (nearestAtomAt (T a) p.2 = nearestAtomAt (T b) p.2) = (nearestAtomAt a p.1 = nearestAtomAt b p.1)
  rw [ha, hb]
  exact propext hIso.injective.eq_iff

end NHBandPoisson.PlanarPoissonSample
