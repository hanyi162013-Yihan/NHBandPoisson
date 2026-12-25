module

public import NHBandPoisson.ProportionalRingOpenPartitionLimit
public import NHBandPoisson.PlanarPoissonWindowCounts

/-! Realize the independent proportional Poisson laws and their
superpositions on the finite product of ordinary Poisson samples. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I]

omit [Fintype I] in
def proportionalPoissonSampleConfiguration (p : I → Ioi (0:ℝ)) (x : I → PlanarPoissonSample.State)
    (i : I) : PlanarVagueMeasure :=
  dilate (inverseSqrtScale (p i)) (PlanarPoissonSample.configuration (x i))

omit [Fintype I] in
theorem measurable_proportionalPoissonSampleConfiguration (p : I → Ioi (0:ℝ)) :
    Measurable (proportionalPoissonSampleConfiguration p) :=
  Measurable.of_eval fun i ↦ ((continuous_dilate_fixed _).measurable.comp
    PlanarPoissonSample.continuous_configuration.measurable).comp (measurable_pi_apply i)

theorem map_proportionalPoissonSampleConfiguration (p : I → Ioi (0:ℝ)) :
    (Measure.pi fun _ : I ↦ PlanarPoissonSample.law).map (proportionalPoissonSampleConfiguration p)=
      (independentProportionalPlanarPoissonLaw p : Measure (I→PlanarVagueMeasure)) := by
  let F (i : I) := dilate (inverseSqrtScale (p i)) ∘ PlanarPoissonSample.configuration
  have hF (i : I) : Measurable (F i) :=
    (continuous_dilate_fixed _).measurable.comp PlanarPoissonSample.continuous_configuration.measurable
  change (Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)).map (fun x i ↦ F i (x i)) =
    Measure.pi (fun i ↦ (proportionalPlanarPoissonLaw (p i) : Measure PlanarVagueMeasure))
  rw [Measure.pi_map_pi (fun i ↦ (hF i).aemeasurable)]
  congr 1
  funext i
  change PlanarPoissonSample.law.map (dilate (inverseSqrtScale (p i)) ∘ PlanarPoissonSample.configuration)=_
  rw [← Measure.map_map (continuous_dilate_fixed _).measurable
    PlanarPoissonSample.continuous_configuration.measurable]
  rfl

def proportionalPartitionPoissonSample (p : I → Ioi (0:ℝ))
    (x : I → PlanarPoissonSample.State) : Option (Option I) → PlanarVagueMeasure :=
  duplicateParentSpectrum (withSuperposedSpectrum (proportionalPoissonSampleConfiguration p x))

theorem measurable_proportionalPartitionPoissonSample (p : I → Ioi (0:ℝ)) :
    Measurable (proportionalPartitionPoissonSample p) :=
  (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable.comp
    (measurable_proportionalPoissonSampleConfiguration p)

theorem map_proportionalPartitionPoissonSample (p : I → Ioi (0:ℝ)) :
    (Measure.pi fun _ : I ↦ PlanarPoissonSample.law).map (proportionalPartitionPoissonSample p)=
      (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I)→PlanarVagueMeasure)) := by
  let F := duplicateParentSpectrum ∘ withSuperposedSpectrum (I:=I)
  have hF : Measurable F := (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable
  change (Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)).map (F ∘ proportionalPoissonSampleConfiguration p) = _
  rw [← Measure.map_map hF (measurable_proportionalPoissonSampleConfiguration p),
    map_proportionalPoissonSampleConfiguration]
  rfl

theorem ae_proportionalPartitionPoissonSample_measure_null (p : I → Ioi (0:ℝ))
    (c : Option (Option I)) {B : Set ℂ} (hB : MeasurableSet B) (hNull : volume B=0) :
    ∀ᵐ x ∂(Measure.pi fun _ : I ↦ PlanarPoissonSample.law),
      (proportionalPartitionPoissonSample p x c).measure B=0 := by
  have hLeaf (i : I) : ∀ᵐ x ∂(Measure.pi fun _ : I ↦ PlanarPoissonSample.law),
      (proportionalPoissonSampleConfiguration p x i).measure B=0 := by
    let r := inverseSqrtScale (p i)
    let F (w : ℂ) := (r:ℝ) • w
    have hF : Measurable F := measurable_const_smul _
    have hPre : volume (F ⁻¹' B)=0 := by
      rw [← Measure.map_apply hF hB,volume_map_positiveSmul,Measure.smul_apply,hNull,smul_zero]
    have hAtom := PlanarPoissonSample.ae_atoms_null_of_volume_null (hF hB) hPre
    filter_upwards [(measurePreserving_eval (fun _ : I ↦ PlanarPoissonSample.law) i).quasiMeasurePreserving.ae hAtom]
      with x hx
    change ((PlanarPoissonSample.atoms (x i)).map F) B=0
    rw [Measure.map_apply hF hB]
    exact hx
  have hSum : ∀ᵐ x ∂(Measure.pi fun _ : I ↦ PlanarPoissonSample.law),
      (superpose (proportionalPoissonSampleConfiguration p x)).measure B=0 := by
    filter_upwards [ae_all_iff.mpr hLeaf] with x hx
    change (∑ i,(proportionalPoissonSampleConfiguration p x i).measure) B=0
    rw [Measure.finsetSum_apply]
    simp only [hx,Finset.sum_const_zero]
  cases c with
  | none => exact hSum
  | some c =>
    cases c with
    | none => exact hSum
    | some i => exact hLeaf i

end NHBandPoisson
