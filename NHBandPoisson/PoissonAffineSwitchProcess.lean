module

public import NHBandPoisson.PoissonOrientedRadialLaw
public import NHBandPoisson.PoissonLineSwitchIntensity

/-! The count of actual nearest ties on any oriented affine line has
the same real-line Poisson switch process law. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

def affineNearestTieTimes {I : Type*} (x : I → ℂ) (a u : ℂ) : Set ℝ :=
  {t | ∃ i j : I, i ≠ j ∧
    (∀ k, dist (x i) (a+(t:ℂ)*u) ≤ dist (x k) (a+(t:ℂ)*u)) ∧
    dist (x i) (a+(t:ℂ)*u) = dist (x j) (a+(t:ℂ)*u)}

theorem dist_normalizedAffineCoordinates (a u w : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    dist (u⁻¹*(w-a)) (t:ℂ) = dist w (a+(t:ℂ)*u) := by
  have hu₀ : u ≠ 0 := fun h ↦ by simp [h] at hu
  have he : u⁻¹*(w-a)-(t:ℂ) = u⁻¹*(w-(a+(t:ℂ)*u)) := by
    field_simp [hu₀] <;> ring
  rw [dist_eq_norm,dist_eq_norm,he,norm_mul,norm_inv,hu,inv_one,one_mul]

theorem affineNearestTieTimes_eq_normalized {I : Type*} (x : I → ℂ) (a u : ℂ) (hu : ‖u‖ = 1) :
    affineNearestTieTimes x a u = nearestTieTimes (fun j ↦ u⁻¹*(x j-a)) := by
  ext t
  simp only [affineNearestTieTimes,nearestTieTimes,mem_ofPred_eq,dist_normalizedAffineCoordinates _ _ _ hu]

@[simp] theorem affineNearestTieTimes_zero_one {I : Type*} (x : I → ℂ) :
    affineNearestTieTimes x 0 1 = nearestTieTimes x := by
  rw [affineNearestTieTimes_eq_normalized x 0 1 (by simp)]
  simp

namespace PlanarPoissonSample

def affineSwitchObservation (a u : ℂ) (p : State) : LocallyFiniteBorelObservation ℝ :=
  lineSwitchObservation (orientedRadialSpectralPoint a u p)

theorem measurable_affineSwitchObservation (a u : ℂ) : Measurable (affineSwitchObservation a u) :=
  measurable_lineSwitchObservation.comp (measurable_orientedRadialSpectralPoint a u)

theorem map_law_affineSwitchObservation (a u : ℂ) (hu : ‖u‖ = 1) :
    law.map (affineSwitchObservation a u) = law.map poissonLineSwitchObservation := by
  change law.map (lineSwitchObservation ∘ orientedRadialSpectralPoint a u) =
    law.map (lineSwitchObservation ∘ radialSpectralPoint)
  rw [← Measure.map_map measurable_lineSwitchObservation (measurable_orientedRadialSpectralPoint a u),
    ← Measure.map_map measurable_lineSwitchObservation (measurable_pi_iff.mpr measurable_radialSpectralPoint),
    map_law_orientedRadialSpectralPoint a u hu]

theorem ae_nearestTieTimes_orientedRadialSpectralPoint (a u : ℂ) (hu : ‖u‖ = 1) :
    ∀ᵐ p ∂law, nearestTieTimes (orientedRadialSpectralPoint a u p) =
      affineNearestTieTimes (radialSpectralPoint p) a u := by
  filter_upwards [ae_exists_equiv_translatedRadialSpectralPoint a] with p ⟨e,he⟩
  have hR : orientedRadialSpectralPoint a u p = (fun j ↦ u⁻¹*(radialSpectralPoint p j-a)) ∘ e := by
    funext j
    change u⁻¹*translatedRadialSpectralPoint a p j = _
    rw [he]
    rfl
  rw [hR,nearestTieTimes_comp_equiv,affineNearestTieTimes_eq_normalized _ _ _ hu]

theorem ae_affineSwitchObservation_measure_eq_count (a u : ℂ) (hu : ‖u‖ = 1) :
    ∀ᵐ p ∂law, (affineSwitchObservation a u p).measure =
      Measure.count.restrict (affineNearestTieTimes (radialSpectralPoint p) a u) := by
  have hLoc :
      MeasurableSet {x : ℕ → ℂ | IsLocallyFiniteMeasure (lineSwitchCountingMeasure x)} :=
    (measurable_lineSwitchCountingMeasure measurable_pi_apply)
      measurableSet_isLocallyFiniteMeasure_real
  have hLocal : ∀ᵐ p ∂law, IsLocallyFiniteMeasure (lineSwitchCountingMeasure (orientedRadialSpectralPoint a u p)) := by
    apply ae_orientedRadialSpectralPoint_of_ae a u hu hLoc
    filter_upwards [ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hp
    exact isLocallyFiniteMeasure_lineSwitchCountingMeasure (by simpa only [dist_zero_right] using hp)
  have hDist := ae_orientedRadialSpectralPoint_of_ae a u hu measurableSet_injective_originDistance
    (ae_distinct_radialSpectralPoint_distances 0)
  filter_upwards [hLocal,hDist,ae_nearestTieTimes_orientedRadialSpectralPoint a u hu] with p hL hD hT
  change (lineSwitchObservation (orientedRadialSpectralPoint a u p)).measure = _
  rw [← hT]
  apply lineSwitchObservation_measure_eq_count hD
  rwa [lineSwitchCountingMeasure,image_lineProperTiePairs_eq _ hD] at hL

theorem lintegral_affineSwitchObservation_eq {B : Set ℝ} (hB : MeasurableSet B)
    (a u : ℂ) (hu : ‖u‖ = 1) :
    (∫⁻ p, (affineSwitchObservation a u p).measure B ∂law) =
      ENNReal.ofReal (4/Real.pi)*volume B := by
  let f (M : LocallyFiniteBorelObservation ℝ) := M.measure B
  have hf : Measurable f :=
    (Measure.measurable_coe hB).comp LocallyFiniteBorelObservation.measurable_measure
  change (∫⁻ p, f (affineSwitchObservation a u p) ∂law) = _
  rw [← lintegral_map hf (measurable_affineSwitchObservation a u),map_law_affineSwitchObservation a u hu,
    lintegral_map hf measurable_poissonLineSwitchObservation,← expectedPoissonLineSwitchMeasure_apply hB,
    expectedPoissonLineSwitchMeasure_eq]
  rfl

end PlanarPoissonSample

end NHBandPoisson
