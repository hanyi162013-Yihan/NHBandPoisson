module

public import NHBandPoisson.PointwiseLeftEigenlineMarginal
public import NHBandPoisson.SpectralResidualMatrixVariationBound

/-! The two eigenline projectors are fixed measurable functions of the
residual matrix. Their joint law inherits the exact variation bounds. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem map_spectralEigenlineMatrixKernel_eq_shifted
    (K : Kernel ℂ (BandMatrix W L)) [IsMarkovKernel K] (i : Site W L) (z : ℂ)
    {X : Type*} [MeasurableSpace X] {f : TwoLineMatrixMark W L → X} (hf : Measurable f) :
    (spectralEigenlineMatrixKernel K i z).map (fun p ↦ f (p.1,p.2-z • 1)) =
      (shiftedSpectralMatrixLaw K z).map (fun A ↦ f (pinnedAdjugateEigenlinePair i A,A)) := by
  let T (A : BandMatrix W L) := A-z • 1
  let G (A : BandMatrix W L) := (pinnedAdjugateEigenlinePair i A,A)
  let F (p : TwoLineMatrixMark W L) := f (p.1,T p.2)
  have hT : Measurable T := (continuous_id.sub continuous_const).measurable
  have hG : Measurable G := (measurable_pinnedAdjugateEigenlinePair i).prodMk measurable_id
  have hF : Measurable F := hf.comp (measurable_fst.prodMk (hT.comp measurable_snd))
  apply Measure.ext_of_lintegral
  intro H hH
  change (∫⁻ x,H x ∂(spectralEigenlineMatrixKernel K i z).map F) =
    ∫⁻ x,H x ∂((K z).map T).map (f ∘ G)
  rw [lintegral_map hH hF, lintegral_map hH (hf.comp hG)]
  change (∫⁻ p, H (F p) ∂spectralEigenlineMatrixKernel K i z) =
    ∫⁻ A,(H ∘ f ∘ G) A ∂(K z).map T
  rw [lintegral_map (hH.comp (hf.comp hG)) hT]
  let test (p : ℂ × TwoLineMatrixMark W L) := H (F p.2)
  have hTest : Measurable test := (hH.comp hF).comp measurable_snd
  change (∫⁻ p, test (z,p) ∂spectralEigenlineMatrixKernel K i z) = _
  rw [← lintegral_spectralEigenlineMatrixKernel K i z hTest]
  rfl

theorem isProbabilityMeasure_shiftedSpectralMatrixLaw
    (K : Kernel ℂ (BandMatrix W L)) [IsMarkovKernel K] (z : ℂ) :
    IsProbabilityMeasure (shiftedSpectralMatrixLaw K z) := by
  have hT : Continuous (fun A : BandMatrix W L ↦ A-z • (1 : BandMatrix W L)) :=
    continuous_id.sub continuous_const
  exact (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).mpr inferInstance

theorem tvDist_map_spectralEigenlineMatrixKernel_le_shifted
    (K : Kernel ℂ (BandMatrix W L)) [IsMarkovKernel K] (i : Site W L) (z w : ℂ)
    {X : Type*} [MeasurableSpace X] {f : TwoLineMatrixMark W L → X} (hf : Measurable f) :
    tvDist ((spectralEigenlineMatrixKernel K i z).map (fun p ↦ f (p.1,p.2-z • 1)))
      ((spectralEigenlineMatrixKernel K i w).map (fun p ↦ f (p.1,p.2-w • 1))) ≤
        tvDist (shiftedSpectralMatrixLaw K z) (shiftedSpectralMatrixLaw K w) := by
  rw [map_spectralEigenlineMatrixKernel_eq_shifted K i z hf,
    map_spectralEigenlineMatrixKernel_eq_shifted K i w hf]
  let _ := isProbabilityMeasure_shiftedSpectralMatrixLaw K z
  let _ := isProbabilityMeasure_shiftedSpectralMatrixLaw K w
  exact tvDist_map_le_of_measurable _ _
    (hf.comp ((measurable_pinnedAdjugateEigenlinePair i).prodMk measurable_id))

theorem tvDist_shifted_spectralEigenlineMatrixLaw_eq
    (K : Kernel ℂ (BandMatrix W L)) [IsMarkovKernel K] (i : Site W L) (z w : ℂ) :
    let Q (a : ℂ) := (spectralEigenlineMatrixKernel K i a).map
      (fun p ↦ (p.1,p.2-a • 1))
    tvDist (Q z) (Q w) = tvDist (shiftedSpectralMatrixLaw K z) (shiftedSpectralMatrixLaw K w) := by
  dsimp only
  let G (A : BandMatrix W L) := (pinnedAdjugateEigenlinePair i A,A)
  have hG : Measurable G := (measurable_pinnedAdjugateEigenlinePair i).prodMk measurable_id
  have h (a : ℂ) := map_spectralEigenlineMatrixKernel_eq_shifted K i a
    (f := id) measurable_id
  simp only [id_eq] at h
  rw [h z, h w]
  change tvDist ((shiftedSpectralMatrixLaw K z).map G) ((shiftedSpectralMatrixLaw K w).map G) = _
  let _ := isProbabilityMeasure_shiftedSpectralMatrixLaw K z
  let _ := isProbabilityMeasure_shiftedSpectralMatrixLaw K w
  apply le_antisymm (tvDist_map_le_of_measurable _ _ hG)
  have h := tvDist_map_le_of_measurable ((shiftedSpectralMatrixLaw K z).map G)
    ((shiftedSpectralMatrixLaw K w).map G) measurable_snd
  rw [Measure.map_map measurable_snd hG, Measure.map_map measurable_snd hG] at h
  simpa only [show Prod.snd ∘ G = id from rfl, Measure.map_id] using h

end NHBandPoisson

