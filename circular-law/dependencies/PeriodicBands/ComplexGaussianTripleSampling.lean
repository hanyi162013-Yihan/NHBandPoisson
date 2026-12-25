module

public import PeriodicBands.ComplexCenteredGaussianMoments
public import PeriodicBands.ProductCoordinateSampling
public import Mathlib.Probability.ProductMeasure

/-! # Three independent standard real Gaussian coordinates realize the exact matching complex Gaussian -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

instance matchingComplexGaussianLaw_gaussian (L : CenteredUnitLaw) :
    IsGaussian (matchingComplexGaussianLaw L).law := matching_complex_gaussian_isGaussian L

theorem complex_centered_gaussian_null_singletons (L : CenteredUnitLaw) [IsGaussian L.law] :
    NullSingletonClass L.law := by
  apply IsGaussian.nullSingletonClass
  intro z hz
  have hc := L.centered
  have hv := L.variance
  rw [hz, integral_dirac] at hc hv
  rw [hc] at hv
  norm_num at hv

theorem complex_centered_gaussian_no_atom_zero (L : CenteredUnitLaw) [IsGaussian L.law] :
    L.law {0} = 0 := by
  letI := complex_centered_gaussian_null_singletons L
  exact measure_singleton 0

def complexGaussianTripleCoordinates : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ × Coordinates 2) where
  toFun x := (x 0, Real.sqrt (1 / 2 : ℝ) • WithLp.toLp 2 (fun j : Fin 2 => x j.succ))
  map_add' x y := by
    apply Prod.ext
    · rfl
    · ext j
      change Real.sqrt (1 / 2 : ℝ) * (x j.succ + y j.succ) =
        Real.sqrt (1 / 2 : ℝ) * x j.succ + Real.sqrt (1 / 2 : ℝ) * y j.succ
      ring
  map_smul' t x := by
    apply Prod.ext
    · rfl
    · ext j
      change Real.sqrt (1 / 2 : ℝ) * (t * x j.succ) = t * (Real.sqrt (1 / 2 : ℝ) * x j.succ)
      ring

theorem complex_gaussian_triple_coordinates_measurePreserving :
    MeasurePreserving complexGaussianTripleCoordinates
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) complexGaussianRawMeasure := by
  have hToLp : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → Coordinates 2)
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) (stdGaussian (Coordinates 2)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hScale : MeasurePreserving (fun x : Coordinates 2 => Real.sqrt (1 / 2 : ℝ) • x)
      (stdGaussian (Coordinates 2)) circularGaussianLaw := by
    refine ⟨by fun_prop, ?_⟩
    exact (gaussianCoordinateLaw_eq_smul_stdGaussian 2 (1 / 2)).symm
  have hProd := (MeasurePreserving.id (gaussianReal 0 1)).prod (hScale.comp hToLp)
  have hSplit := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 1) 0
  convert hProd.comp hSplit using 1
  · rfl
  · rfl

def matchingComplexGaussianTripleMap (L : CenteredUnitLaw) : (Fin 3 → ℝ) →ₗ[ℝ] ℂ :=
  (complexGaussianMixture (Complex.sqrt (complexEntrySecondMoment L))
    (Real.sqrt (1 - ‖complexEntrySecondMoment L‖))).comp complexGaussianTripleCoordinates

theorem matching_complex_gaussian_triple_measurePreserving (L : CenteredUnitLaw) :
    MeasurePreserving (matchingComplexGaussianTripleMap L)
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) (matchingComplexGaussianLaw L).law := by
  have hMix : MeasurePreserving
      (complexGaussianMixture (Complex.sqrt (complexEntrySecondMoment L))
        (Real.sqrt (1 - ‖complexEntrySecondMoment L‖)))
      complexGaussianRawMeasure (matchingComplexGaussianLaw L).law :=
    ⟨complex_gaussian_mixture_measurable _ _, rfl⟩
  exact hMix.comp complex_gaussian_triple_coordinates_measurePreserving

theorem gaussian_triple_group_readout_measurePreserving (d : ℕ) :
    MeasurePreserving
      (fun x : Fin (d * 3) → ℝ => fun j : Fin d => fun k : Fin 3 => x (finProdFinEquiv (j, k)))
      (Measure.pi (fun _ : Fin (d * 3) => gaussianReal 0 1))
      (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin 3 => gaussianReal 0 1))) := by
  have hFlat := product_coordinate_sampling_measurePreserving (gaussianReal 0 1)
    (finProdFinEquiv : Fin d × Fin 3 ≃ Fin (d * 3)) finProdFinEquiv.injective
  have hCurry : MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin 3) ℝ)
      (Measure.pi (fun _ : Fin d × Fin 3 => gaussianReal 0 1))
      (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin 3 => gaussianReal 0 1))) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (fun _ : Fin d => fun _ : Fin 3 => gaussianReal 0 1))
  exact hCurry.comp hFlat

end PeriodicBands
