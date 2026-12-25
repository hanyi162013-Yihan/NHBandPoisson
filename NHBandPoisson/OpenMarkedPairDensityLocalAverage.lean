module

public import NHBandPoisson.OpenMarkedPairLocalAverage
public import NHBandPoisson.BandMarkedPairVariation

/-! Apply the common marked pair density estimate to the ordinary
path and read off the local average bound used for multiple hits. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

theorem bandRowPairGapMeasure_path {W ℓ : ℕ} (a : Site W ℓ) :
    bandRowPairGapMeasure (.path ℓ) a = openRowPairGapMeasure a := rfl

theorem exists_openMarkedPairLocalAverage : ∃ A>0, OpenMarkedPairLocalAverage A := by
  let C := Real.exp 24/(3*Real.pi/8)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro W ℓ hW a
  let Spt := BandPairSupport.path ℓ
  let D := bandMarkedPairStableGapDensity Spt a a
  have hLaw := bandRowPairGapMeasure_eq_withStableDensity Spt hW (bandPairRegularLaw_path hW) a a
  rw [show bandRowPairGapMeasure Spt a = openRowPairGapMeasure a from bandRowPairGapMeasure_path a] at hLaw
  refine ⟨D,measurable_bandMarkedPairStableGapDensity Spt a a,hLaw,?_⟩
  intro R hR hScale
  apply ae_of_all
  intro g
  apply ae_of_all
  intro z
  have hEq : C/R^2=gaussianHolomorphicDiskScale R := by
    unfold C gaussianHolomorphicDiskScale
    rw [div_div]
    congr 1
    ring
  rw [hEq]
  exact (bandMarkedPairStableGapDensity_variation Spt hW a a z g hR hScale
    (ζ := 0) (by simpa only [norm_zero] using (by positivity : 0≤R/2))).1

end NHBandPoisson
