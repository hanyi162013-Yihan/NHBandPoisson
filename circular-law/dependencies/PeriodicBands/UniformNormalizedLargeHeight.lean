module

public import PeriodicBands.IndependentProfileSequence
public import EllipticLaw.Appendix.UpperHalfPlaneEquicontinuity

/-! # Actual normalized reference-resolvent convergence at large heights -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def uniformSequenceMeanBlock (P : IndependentProfileSequence) (z : ℂ) (n : ℕ) (ξ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  normalizedOriginalMeanBlock (fun _ => uniformRealEntryLaw) (P.S n) (Matrix.scalar (Fin (P.size n)) z) ξ

theorem uniformSequenceMeanBlock_norm_le (P : IndependentProfileSequence) (z : ℂ)
    (n : ℕ) {ξ : ℂ} (hξ : 0 < ξ.im) : ‖uniformSequenceMeanBlock P z n ξ‖ ≤ 2 / ξ.im := by
  haveI := P.nonempty n
  exact normalizedOriginalMeanBlock_norm_le _ _ _ hξ

theorem uniformSequenceMeanBlock_differentiableAt (P : IndependentProfileSequence) (z : ℂ)
    (n : ℕ) {ξ : ℂ} (hξ : 0 < ξ.im) : DifferentiableAt ℂ (uniformSequenceMeanBlock P z n) ξ :=
  normalizedOriginalMeanBlock_differentiableAt _ _ _ hξ

theorem uniformSequenceMeanBlock_equicontinuous (P : IndependentProfileSequence) (z : ℂ) :
    EquicontinuousOn (uniformSequenceMeanBlock P z) positiveImaginaryDomain := by
  apply upperHalfPlane_equicontinuous_of_resolvent_bound
  intro n ξ ζ hξ hζ
  haveI := P.nonempty n
  exact normalizedOriginalMeanBlock_lipschitz _ _ _ hξ hζ

theorem uniformSequenceMeanBlock_large_height_bound (P : IndependentProfileSequence) (z : ℂ)
    {η : ℝ} (hη : 4 < η) (n : ℕ) :
    ‖uniformSequenceMeanBlock P z n ((η : ℂ) * Complex.I) -
      dysonReferenceBlock (ellipticDysonV 0 z η) (ellipticDysonB 0 z η)‖ ≤
      2 * ((2 / η) * (2 * uniformDysonRowError (P.epsilon n) ((η : ℂ) * Complex.I)) /
        (1 - 2 * (2 / η) ^ 2)) := by
  haveI := P.nonempty n
  have hη0 : 0 < η := by linarith
  have hSmall := large_height_contraction_factor hη
  have hRate : 0 ≤ (2 / η) * (2 * uniformDysonRowError (P.epsilon n) ((η : ℂ) * Complex.I)) /
      (1 - 2 * (2 / η) ^ 2) := by
    have he := uniformDysonRowError_nonneg (P.epsilon_nonneg n)
      (show 0 < (((η : ℂ) * Complex.I).im) by simpa using! hη0)
    positivity
  exact normalizedVertexBlock_sub_norm_le _ _ hRate (fun i =>
    uniform_original_vertex_large_height_bound (P.S n) (P.nonneg n) (P.row_sum n) (P.col_sum n)
      (P.epsilon_nonneg n) (P.entry_le n) z hη i)

theorem uniformSequenceMeanBlock_large_height_tendsto (P : IndependentProfileSequence) (z : ℂ)
    {η : ℝ} (hη : 4 < η) :
    Tendsto (fun n => uniformSequenceMeanBlock P z n ((η : ℂ) * Complex.I)) atTop
      (nhds (dysonReferenceBlock (ellipticDysonV 0 z η) (ellipticDysonB 0 z η))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (uniformDysonRowError_tendsto_zero ((η : ℂ) * Complex.I)).comp P.vanishing
  have hRate := (((h.const_mul 2).const_mul (2 / η)).div_const (1 - 2 * (2 / η) ^ 2)).const_mul 2
  apply squeeze_zero (fun n => norm_nonneg _) (uniformSequenceMeanBlock_large_height_bound P z hη)
  simpa only [mul_zero, zero_div] using! hRate

end PeriodicBands
