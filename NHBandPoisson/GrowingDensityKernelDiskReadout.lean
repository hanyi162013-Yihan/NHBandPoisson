module

public import NHBandPoisson.GrowingDensityKernelThetaShare

/-! The central deleted row readout as a test of the actual increment and
missing-direction law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measurable_growingDensityPinRadialReadout {W n : ℕ} (z : ℂ) (i : Site W n) :
    Measurable (fun v : BandVector W n ↦
      Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i)) := by
  have hMass : Measurable (fun v : BandVector W n ↦ blockMass v i.1) :=
    (continuous_blockMass i.1).measurable
  have hS : Measurable (fun v : BandVector W n ↦ openKernelNeighborMass v i.1) :=
    (continuous_openKernelNeighborMass i.1).measurable
  have hPin : Measurable (fun v : BandVector W n ↦ ‖v i‖^2) := (measurable_pi_apply i).norm.pow_const 2
  unfold growingDensityPinTilt growingDensityPinShare
  exact Real.continuous_exp.measurable.comp
    (((measurable_const.div (hS.div hMass)).const_mul (-(W:ℝ))).mul (hPin.div hMass))

theorem integral_growingDensityOpenPinRadialReadout_eq_exterior {W n : ℕ}
    (z : ℂ) (i : Site W n) :
    (∫ A, let v := pinnedRowCandidate A z i
      Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i) ∂openMatrixLaw W n) =
    ∫ x : BoxRowExterior (growingDensityOpenRowSupport W n) i → ℂ,
      let v := pinnedRowCandidate (assembleBoxRowExterior (growingDensityOpenRowSupport W n) i x) z i
      Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i)
      ∂Measure.pi (fun _ : BoxRowExterior (growingDensityOpenRowSupport W n) i ↦ entryLaw W) := by
  let R (v : BandVector W n) := Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i)
  let P := growingDensityOpenRowSupport W n
  let A (x : BoxRowExterior P i → ℂ) := assembleBoxRowExterior P i x
  let hR := measurable_growingDensityPinRadialReadout z i
  let hCand := measurable_pinnedRowCandidate_fixedParameter z i
  have hL : Measurable (fun M ↦ R (pinnedRowCandidate M z i)) := hR.comp hCand
  have hRight : Measurable (fun x ↦ R (pinnedRowCandidate (A x) z i)) :=
    hL.comp (continuous_assembleBoxRowExterior P i).measurable
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _) hL.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _) hRight.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_openPinnedRowCandidate_eq_exterior z i
    (fun v ↦ ENNReal.ofReal (R v)) (ENNReal.measurable_ofReal.comp hR))

theorem lintegral_growingDensityOpenPinRadialReadout_eq_increment_share {W n : ℕ}
    (hW : 0 < W) (z : ℂ) (i : Site W (n+1)) :
    (∫⁻ A, let v := pinnedRowCandidate A z i
      ENNReal.ofReal (Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i))
        ∂openMatrixLaw W (n+1)) =
      ∫⁻ A, let v := pinnedRowCandidate A z i
        ENNReal.ofReal (Real.exp (-(W:ℝ)*growingDensityIncrementTilt i.1 (‖z‖^2)
          (openKernelLogMassIncrements v)*growingDensityPinShare v i)) ∂openMatrixLaw W (n+1) := by
  apply lintegral_congr_ae
  filter_upwards [ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW z i] with A hA
  have hM (b : Fin (n+1)) : 0 < blockMass (pinnedRowCandidate A z i) b :=
    blockMass_pos_of_coords_ne_zero hW _ hA b
  simp only [growingDensityPinTilt_eq_incrementTilt z _ i hM]

theorem exists_growingDensityReferenceRing_diskFraction_fullRow_error {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ K > 0, ∃ C > 0, ∀ κ ≥ K, ∀ W : ℕ, 0 < W → ∀ j : Fin W, ∀ z ∈ bulk δ,
      let r := growingDensityReferencePathBlocks κ W
      let i := growingDensityReferencePin κ j
      |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) (‖z‖^2)-
        (1-∫ A, let v := pinnedRowCandidate A z i
          Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i) ∂openMatrixLaw W r)|≤
            C*(W:ℝ)⁻¹^5 := by
  obtain ⟨K,hK,C,hC,h⟩ := exists_growingDensityReferenceRing_diskFraction_pinTilt_error hδ hδ'
  refine ⟨K,hK,C,hC,?_⟩
  intro κ hκ W hW j z hz r i
  rw [integral_growingDensityOpenPinRadialReadout_eq_exterior z i]
  exact h κ hκ W hW j z hz

end NHBandPoisson
