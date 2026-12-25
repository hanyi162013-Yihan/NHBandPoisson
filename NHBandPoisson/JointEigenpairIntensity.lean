module

public import NHBandPoisson.JointSpectralMatrixKernel
public import NHBandPoisson.EigenlineMarkedDensity
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! The two projective eigenlines and the constrained matrix form a
joint conditional law with the ordinary mean density as marginal. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev TwoLineMatrixMark (W ℓ : ℕ) :=
  (BandMatrix W ℓ × BandMatrix W ℓ) × BandMatrix W ℓ

noncomputable def jointEigenlineMatrixMark (i : Site W ℓ)
    (p : ℂ × BandMatrix W ℓ) : TwoLineMatrixMark W ℓ :=
  (pinnedAdjugateEigenlinePair i (p.2-p.1 • 1),p.2)

theorem measurable_jointEigenlineMatrixMark (i : Site W ℓ) :
    Measurable (jointEigenlineMatrixMark i) := by
  have h : Continuous (fun p : ℂ × BandMatrix W ℓ ↦ p.2-p.1 • (1:BandMatrix W ℓ)) :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  exact ((measurable_pinnedAdjugateEigenlinePair i).comp h.measurable).prodMk measurable_snd

noncomputable def boxJointEigenlineMatrixLaw (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (i : Site W ℓ) (z : ℂ) : Measure (TwoLineMatrixMark W ℓ) :=
  (boxSpectralMatrixKernel R z).map (fun A ↦ jointEigenlineMatrixMark i (z,A))

theorem measurable_boxJointEigenlineMatrixLaw (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (i : Site W ℓ) :
    Measurable (boxJointEigenlineMatrixLaw R i) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let F : TwoLineMatrixMark W ℓ → ℝ≥0∞ := S.indicator 1
  let H (p : ℂ × BandMatrix W ℓ) := F (jointEigenlineMatrixMark i p)
  have hF : Measurable F := measurable_const.indicator hS
  have hH : Measurable H := hF.comp (measurable_jointEigenlineMatrixMark i)
  have h (z : ℂ) : boxJointEigenlineMatrixLaw R i z S=∫⁻ A,H (z,A) ∂boxSpectralMatrixKernel R z := by
    rw [← lintegral_indicator_one hS]
    unfold boxJointEigenlineMatrixLaw
    have hM : Measurable (fun A : BandMatrix W ℓ ↦ jointEigenlineMatrixMark i (z,A)) :=
      (measurable_jointEigenlineMatrixMark i).comp (measurable_const.prodMk measurable_id)
    exact lintegral_map hF hM
  simp_rw [h]
  exact hH.lintegral_kernel_prod_right'

noncomputable def boxJointEigenlineMatrixKernel (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (i : Site W ℓ) : Kernel ℂ (TwoLineMatrixMark W ℓ) :=
  ⟨boxJointEigenlineMatrixLaw R i,measurable_boxJointEigenlineMatrixLaw R i⟩

instance (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (i : Site W ℓ) :
    IsMarkovKernel (boxJointEigenlineMatrixKernel R i) := by
  constructor
  intro z
  change IsProbabilityMeasure ((boxSpectralMatrixKernel R z).map
    (fun A ↦ jointEigenlineMatrixMark i (z,A)))
  have h : Measurable (fun A : BandMatrix W ℓ ↦ jointEigenlineMatrixMark i (z,A)) :=
    (measurable_jointEigenlineMatrixMark i).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance

theorem lintegral_boxJointEigenlineMatrixKernel (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (i : Site W ℓ) (z : ℂ) {F : ℂ × TwoLineMatrixMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A,F (z,jointEigenlineMatrixMark i (z,A)) ∂boxSpectralMatrixKernel R z)=
      ∫⁻ p,F (z,p) ∂boxJointEigenlineMatrixKernel R i z := by
  have hM : Measurable (fun A : BandMatrix W ℓ ↦ jointEigenlineMatrixMark i (z,A)) :=
    (measurable_jointEigenlineMatrixMark i).comp (measurable_const.prodMk measurable_id)
  have hFz : Measurable (fun p : TwoLineMatrixMark W ℓ ↦ F (z,p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change _=∫⁻ p,F (z,p) ∂(boxSpectralMatrixKernel R z).map (fun A ↦ jointEigenlineMatrixMark i (z,A))
  exact (lintegral_map hFz hM).symm

theorem lintegral_ringJointEigenpairIntensity (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {F : ℂ × TwoLineMatrixMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,
      let z := orderedEigenvalues A j
      F (z,jointEigenlineMatrixMark i (z,A)) ∂matrixLaw W ℓ)=
      ∫⁻ z,finiteRingDensity W ℓ z*∫⁻ p,F (z,p) ∂boxJointEigenlineMatrixKernel Adjacent i z := by
  have hL : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ F (p.1,jointEigenlineMatrixMark i p)) :=
    hF.comp (measurable_fst.prodMk (measurable_jointEigenlineMatrixMark i))
  rw [lintegral_ringSpectralMatrixKernel hW hℓ hL]
  simp_rw [lintegral_boxJointEigenlineMatrixKernel Adjacent i _ hF]

theorem lintegral_openJointEigenpairIntensity (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ)
    {F : ℂ × TwoLineMatrixMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,
      let z := orderedEigenvalues A j
      F (z,jointEigenlineMatrixMark i (z,A)) ∂openMatrixLaw W ℓ)=
      ∫⁻ z,finiteOpenDensity W ℓ z*∫⁻ p,F (z,p) ∂boxJointEigenlineMatrixKernel OpenAdjacent i z := by
  have hL : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ F (p.1,jointEigenlineMatrixMark i p)) :=
    hF.comp (measurable_fst.prodMk (measurable_jointEigenlineMatrixMark i))
  rw [lintegral_openSpectralMatrixKernel hW hℓ hL]
  simp_rw [lintegral_boxJointEigenlineMatrixKernel OpenAdjacent i _ hF]

end NHBandPoisson
