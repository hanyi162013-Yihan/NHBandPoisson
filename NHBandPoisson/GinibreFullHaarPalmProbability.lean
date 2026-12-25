module

public import NHBandPoisson.GinibreRankOneFullHaarPalmDisintegration

/-! The normalized mass law and the Haar directions give a probability
law on the full Palm projector. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem isProbabilityMeasure_ginibreRankOneFullHaarPalm
    (l n : ℕ) (a : ℂ) (ha : crossoverRankOneSpectralDensity l n a≠0) :
    let d := crossoverRankOneRingLayout l n
    let q := schurFlagRingPivots d (by omega : 1≤1+n)
    IsProbabilityMeasure (ginibreRankOneFullHaarPalm d q a) := by
  intro d q
  let μ := ginibreRankOneHaarMassPalm d q a
  let κ := Measure.pi (fun _ : Fin (l+1) ↦ kernelSphereLaw (Fin (1+n)))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreRankOneHaarMassPalm_of_density_ne_zero l n a ha
  let T (p : (Fin (l+1)→ℝ)×(Fin (l+1)→Fin (1+n)→ℂ)) := ginibreEigenlineFromBlockDirections ((a,p.1),p.2)
  have hT : Measurable T := measurable_ginibreEigenlineFromBlockDirections.comp
    (((measurable_const (a:=a)).prodMk measurable_fst).prodMk measurable_snd)
  change IsProbabilityMeasure ((μ.prod κ).map T)
  exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance

end NHBandPoisson
