module

public import NHBandPoisson.PoissonOrderedPlanePrefixDensity
public import NHBandPoisson.CountableSeparatedAlmostSureSpectra

/-! Independent Poisson samples at different centers have independent
finite ranked prefixes with the explicit planar densities. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem map_independentPlanarPoissonSampleLaw_radialSpectralPoint_prefix_densities
    {C : Type*} (E : Finset C) (k : E → ℕ) :
    (independentPlanarPoissonSampleLaw C).map
      (fun x (c : E) (j : Fin (k c + 1)) ↦ PlanarPoissonSample.radialSpectralPoint (x c.val) j.val) =
      Measure.pi (fun c : E ↦ (volume : Measure (Fin (k c + 1) → ℂ)).withDensity
        PlanarPoissonSample.orderedPlanarPrefixDensity) := by
  let P (c : E) (x : PlanarPoissonSample.State) (j : Fin (k c + 1)) := PlanarPoissonSample.radialSpectralPoint x j.val
  let R := E.restrict (π := fun _ : C ↦ PlanarPoissonSample.State)
  let T := Pi.map P
  have hP c : Measurable (P c) := measurable_pi_iff.mpr fun j ↦ PlanarPoissonSample.measurable_radialSpectralPoint j.val
  have hR : Measurable R := measurable_pi_iff.mpr fun c ↦ measurable_pi_apply c.val
  have hT : Measurable T := measurable_pi_iff.mpr fun c ↦ (hP c).comp (measurable_pi_apply c)
  let : ∀ c : E, IsProbabilityMeasure (PlanarPoissonSample.law.map (P c)) := fun c ↦
    (Measure.isProbabilityMeasure_map_iff (hP c).aemeasurable).mpr inferInstance
  change (independentPlanarPoissonSampleLaw C).map (T ∘ R) = _
  rw [← Measure.map_map hT hR, show (independentPlanarPoissonSampleLaw C).map R =
      Measure.pi (fun _ : E ↦ PlanarPoissonSample.law) from Measure.infinitePi_map_restrict _ (I := E)]
  calc
    _ = Measure.pi (fun c : E ↦ PlanarPoissonSample.law.map (P c)) :=
      Measure.pi_map_pi (f := P) (fun c ↦ (hP c).aemeasurable)
    _ = _ := congrArg Measure.pi (funext fun c ↦ PlanarPoissonSample.map_law_radialSpectralPoint_prefix_density (k c))

end NHBandPoisson
