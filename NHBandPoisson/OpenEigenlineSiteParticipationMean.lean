module

public import NHBandPoisson.OpenEigenlineBlockDirectionLaw
public import NHBandPoisson.EigenlineSiteParticipationMean

/-! The same conditional participation mean holds for open-chain
left and right eigenpair counting measures. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {L : ℕ}

theorem lintegral_openRightEigenpairCountingMeasure_siteIPR_mul_profile (n : ℕ)
    (f : ℂ × (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (markedSiteIPR p.2)
      ∂openRightEigenpairCountingMeasure (n + 1) L) =
      ENNReal.ofReal ((2 : ℝ) / (n + 2)) *
        (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (∑ b : Fin L, (markedBlockMass p.2 b) ^ 2)
          ∂openRightEigenpairCountingMeasure (n + 1) L) :=
  lintegral_eigenpairMeasure_siteIPR_mul_profile_of_map n _
    (map_openRightEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos n))
    ((ae_openRightEigenpairCountingMeasure_positiveBlockProjector (Nat.succ_pos n)).mono fun _ h b ↦
      (h.2 b).ne') f hf

theorem lintegral_openLeftEigenpairCountingMeasure_siteIPR_mul_profile (n : ℕ)
    (f : ℂ × (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (markedSiteIPR p.2)
      ∂openLeftEigenpairCountingMeasure (n + 1) L) =
      ENNReal.ofReal ((2 : ℝ) / (n + 2)) *
        (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (∑ b : Fin L, (markedBlockMass p.2 b) ^ 2)
          ∂openLeftEigenpairCountingMeasure (n + 1) L) := by
  have hSupport : ∀ᵐ p ∂openLeftEigenpairCountingMeasure (n + 1) L, ∀ b, markedBlockMass p.2 b ≠ 0 := by
    rw [openLeftEigenpairCountingMeasure_eq_map]
    apply (ae_map_iff measurable_conjugateSpectralMark.aemeasurable ?_).mpr
    · exact (ae_openRightEigenpairCountingMeasure_positiveBlockProjector (Nat.succ_pos n)).mono
        fun _ h b ↦ (h.2 b).ne'
    · rw [show {p : EigenpairMark (n + 1) L | ∀ b, markedBlockMass p.2 b ≠ 0} =
        ⋂ b : Fin L, {p | markedBlockMass p.2 b ≠ 0} by ext p; simp]
      exact MeasurableSet.iInter fun b ↦ (measurableSet_eq_fun
        ((continuous_markedBlockMass b).measurable.comp measurable_snd) measurable_const).compl
  exact lintegral_eigenpairMeasure_siteIPR_mul_profile_of_map n _
    (map_openLeftEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos n)) hSupport f hf

end NHBandPoisson
