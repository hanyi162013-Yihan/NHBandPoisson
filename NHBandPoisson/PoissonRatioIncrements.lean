module

public import NHBandPoisson.PoissonDerivativeTail
public import NHBandPoisson.PoissonShiftShareSymmetry

/-! Section 4.1. Consecutive increments telescope for every positive
profile. The measured increment law is independent of the deleted
coordinate within the chosen block. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeLogRatio (r j : Fin (n+1)) (y : Fin n → ℝ) :=
  openPathPrefixLog y r - openPathPrefixLog y j

theorem continuous_probeLogRatio (r j : Fin (n+1)) : Continuous (probeLogRatio r j) := by
  have hp (b : Fin (n+1)) : Continuous (fun y : Fin n → ℝ ↦ openPathPrefixLog y b) := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    by_cases h : i.val < b.val
    · simp only [h,ite_true]; exact continuous_apply _
    · simp only [h,ite_false]; exact continuous_const
  exact (hp r).sub (hp j)

theorem probeLogRatio_kernel {v : BandVector W (n+1)} (h : ∀ k,0 < blockMass v k)
    (r j : Fin (n+1)) :
    probeLogRatio r j (openKernelLogMassIncrements v) =
      Real.log (blockMass v r) - Real.log (blockMass v j) := by
  let y := openKernelLogMassIncrements v
  have he (b : Fin (n+1)) : openPathPrefixLog y b =
      Real.log (blockMass v b) - Real.log (blockMass v 0) := by
    induction b using Fin.induction with
    | zero => simp [openPathPrefixLog]
    | succ i ih =>
      have hinc := congrFun (pathLogMassIncrements_pinnedProfileMass y) i
      rw [pathLogMassIncrements,pinnedProfileMass_openPathCumulativeLog,
        pinnedProfileMass_openPathCumulativeLog,Real.log_exp,Real.log_exp] at hinc
      have hlog : y i = Real.log (blockMass v i.succ) - Real.log (blockMass v i.castSucc) :=
        Real.log_div (h _).ne' (h _).ne'
      linarith only [ih,hinc,hlog]
  unfold probeLogRatio
  rw [he,he]
  ring

theorem probeRatio_exp_half {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Real.sqrt (a/b) = Real.exp ((Real.log a - Real.log b)/2) := by
  have he : Real.exp ((Real.log a - Real.log b)/2)^2 = a/b := by
    rw [sq,← Real.exp_add,add_halves,Real.exp_sub,Real.exp_log ha,Real.exp_log hb]
  rw [← he,Real.sqrt_sq (Real.exp_pos _).le]

theorem probeKernelIncrements_permute (z : ℂ) (A : BandMatrix W (n+1)) (r : Fin (n+1))
    (j : Fin W) (σ : Equiv.Perm (Fin W))
    (h : (principalMinor (shiftedBandMatrix A z) (r,σ j)).det ≠ 0)
    (h' : (principalMinor (shiftedBandMatrix (A.submatrix (blockCoordinatePermutation (n+1) σ)
      (blockCoordinatePermutation (n+1) σ)) z) (r,j)).det ≠ 0) :
    openKernelLogMassIncrements (pinnedRowCandidate (A.submatrix (blockCoordinatePermutation (n+1) σ)
      (blockCoordinatePermutation (n+1) σ)) z (r,j)) =
      openKernelLogMassIncrements (pinnedRowCandidate A z (r,σ j)) := by
  let τ := blockCoordinatePermutation (n+1) σ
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
  have hm : blockMass (v ∘ τ) = blockMass v :=
    funext fun b ↦ Equiv.sum_comp σ (fun a ↦ ‖v (b,a)‖^2)
  rw [← he]
  unfold openKernelLogMassIncrements
  rw [hm]

theorem probeKernelIncrement_law (k : ℕ) (z : ℂ) (r : Fin (n+1)) (a : Fin (k+2))
    {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2))
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ A,G (openKernelLogMassIncrements (pinnedRowCandidate A z (r,a)))
      ∂openMatrixLaw (k+2) (n+1)) =
      ∫⁻ y,G y ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
  refine Eq.trans ?_ (lintegral_growingDensityPinnedIncrementLaw k z r hδ hq hWide hG)
  let σ := Equiv.swap a 0
  let τ := blockCoordinatePermutation (n+1) σ
  let T (A : BandMatrix (k+2) (n+1)) := A.submatrix τ τ
  have hT : Measurable T := (continuous_id.matrix_submatrix τ τ).measurable
  have hL : (openMatrixLaw (k+2) (n+1)).map T = openMatrixLaw (k+2) (n+1) :=
    openMatrixLaw_map_blockCoordinatePermutation σ
  have hW : 0 < k+2 := by omega
  have h := ae_openShiftedPrincipalMinor_ne_zero hW z (r,a)
  rw [← hL] at h
  have hm : Measurable (fun A ↦ G (openKernelLogMassIncrements (pinnedRowCandidate A z (r,a)))) :=
    hG.comp ((measurable_openKernelLogMassIncrements _ _).comp
      (measurable_pinnedRowCandidate_fixedParameter _ _))
  nth_rw 1 [← hL]
  rw [lintegral_map hm hT]
  apply lintegral_congr_ae
  filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z (r,σ a),ae_of_ae_map hT.aemeasurable h]
    with A ha hb
  unfold T τ
  rw [probeKernelIncrements_permute _ _ _ _ _ ha hb,show σ a = 0 from Equiv.swap_apply_left _ _]

end NHBandPoisson

