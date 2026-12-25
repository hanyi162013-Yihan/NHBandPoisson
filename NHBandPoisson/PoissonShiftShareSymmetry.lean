module

public import NHBandPoisson.PoissonShiftShareMean
public import NHBandPoisson.PoissonProbeLogMoments
public import NHBandPoisson.OpenResolventColumnSymmetry
public import NHBandPoisson.PinnedResolventKernel

/-! Move the share estimate from coordinate zero to any row, and from
the whole Gaussian path to its deleted-row exterior. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeMatrixShare_permute (z : ℂ) (A : BandMatrix W n) (r : Fin n) (j : Fin W)
    (σ : Equiv.Perm (Fin W))
    (h : (principalMinor (shiftedBandMatrix A z) (r,σ j)).det ≠ 0)
    (h' : (principalMinor (shiftedBandMatrix (A.submatrix (blockCoordinatePermutation n σ)
      (blockCoordinatePermutation n σ)) z) (r,j)).det ≠ 0) :
    probeMatrixShare (r,j) z (A.submatrix (blockCoordinatePermutation n σ)
      (blockCoordinatePermutation n σ)) = probeMatrixShare (r,σ j) z A := by
  let τ := blockCoordinatePermutation n σ
  let v := pinnedRowCandidate A z (r,σ j)
  have he : v ∘ τ = pinnedRowCandidate (A.submatrix τ τ) z (r,j) := by
    refine eq_pinnedRowCandidate_of_retainedEquations _ _ _ h' _ (pinnedRowCandidate_at_pin _ _ _) ?_
    intro l hl
    have hne : τ l ≠ (r,σ j) := τ.injective.ne hl
    rw [shiftedBandMatrix_submatrix_perm]
    have hrow : ((shiftedBandMatrix A z).submatrix τ τ *ᵥ (v ∘ τ)) l =
        (shiftedBandMatrix A z *ᵥ v) (τ l) :=
      Equiv.sum_comp τ (fun k ↦ shiftedBandMatrix A z (τ l) k * v k)
    rw [hrow]
    unfold v
    rw [shiftedBandMatrix_mulVec_pinnedRowCandidate _ _ _ h]
    simp [hne]
  have hm : blockMass (v ∘ τ) r = blockMass v r :=
    Equiv.sum_comp σ (fun j ↦ ‖v (r,j)‖^2)
  unfold probeMatrixShare growingDensityPinShare
  rw [← he,hm]
  rfl

theorem probeMatrixShare_mean_eq (hW : 0 < W) (z : ℂ) (r : Fin n) (a b : Fin W) (t : ℝ) :
    (∫⁻ A, ENNReal.ofReal (t * probeMatrixShare (r,a) z A) ∂openMatrixLaw W n) =
      ∫⁻ A, ENNReal.ofReal (t * probeMatrixShare (r,b) z A) ∂openMatrixLaw W n := by
  let σ := Equiv.swap a b
  let τ := blockCoordinatePermutation n σ
  let T (A : BandMatrix W n) := A.submatrix τ τ
  have hT : Measurable T := (continuous_id.matrix_submatrix τ τ).measurable
  have hL : (openMatrixLaw W n).map T = openMatrixLaw W n :=
    openMatrixLaw_map_blockCoordinatePermutation σ
  have h := ae_openShiftedPrincipalMinor_ne_zero hW z (r,a)
  rw [← hL] at h
  nth_rw 1 [← hL]
  rw [lintegral_map ((measurable_probeMatrixShare (r,a) z).const_mul t).ennreal_ofReal hT]
  apply lintegral_congr_ae
  filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z (r,σ a),ae_of_ae_map hT.aemeasurable h]
    with A ha hb
  rw [probeMatrixShare_permute _ _ _ _ _ ha hb,show σ a = b from Equiv.swap_apply_left _ _]

theorem probeMatrixShare_mean_exterior (z : ℂ) (i : Site W n) (t : ℝ) :
    (∫⁻ A, ENNReal.ofReal (t * probeMatrixShare i z A) ∂openMatrixLaw W n) =
      ∫⁻ p, ENNReal.ofReal (t * probeMatrixShare i z (probeOpenBase i p)) ∂probeExteriorLaw i := by
  let P := probeOpenSupport W n
  have hf := ((measurable_probeMatrixShare i z).const_mul t).ennreal_ofReal
  have hg := (continuous_assembleSplitBoxRow P i).measurable
  rw [openMatrixLaw_eq_map_splitBoxRow W n i,lintegral_map hf hg,lintegral_prod (fun a ↦ ENNReal.ofReal (t * probeMatrixShare i z (assembleSplitBoxRow P i a))) (hf.comp hg).aemeasurable]
  apply lintegral_congr
  intro p
  simp only [probeMatrixShare,assembleSplitBoxRow,pinnedRowCandidate_addGaussianRow,
    lintegral_const,measure_univ,mul_one]
  rfl

end NHBandPoisson

