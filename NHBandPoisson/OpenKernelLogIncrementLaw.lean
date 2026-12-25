module

public import NHBandPoisson.OpenKernelEndpointMoment
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The exact law of the consecutive log-mass ratios of the row-deleted
open matrix kernel. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

def openKernelLogMassIncrements {W n : ℕ} (v : BandVector W (n + 1)) (j : Fin n) : ℝ :=
  Real.log (blockMass v j.succ / blockMass v j.castSucc)

theorem measurable_openKernelLogMassIncrements (W n : ℕ) :
    Measurable (openKernelLogMassIncrements (W := W) (n := n)) := by
  apply measurable_pi_iff.mpr
  intro j
  exact Real.measurable_log.comp
    ((continuous_blockMass j.succ).measurable.div (continuous_blockMass j.castSucc).measurable)

theorem openKernelLogMassIncrements_smul {W n : ℕ} (a : ℂ) (ha : a ≠ 0) (v : BandVector W (n + 1)) :
    openKernelLogMassIncrements (a • v) = openKernelLogMassIncrements v := by
  funext j
  unfold openKernelLogMassIncrements
  rw [blockMass_smul, blockMass_smul, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))]

theorem openKernelLogMassIncrements_unitary {W n : ℕ} (U : Fin (n + 1) → Matrix (Fin W) (Fin W) ℂ)
    (hU : ∀ b, U b * (U b)ᴴ = 1) (v : BandVector W (n + 1)) :
    openKernelLogMassIncrements (diagonalBlockMatrix U *ᵥ v) = openKernelLogMassIncrements v := by
  have h (b : Fin (n + 1)) : (U b)ᴴ * U b = 1 := mul_eq_one_comm.mp (hU b)
  funext j
  unfold openKernelLogMassIncrements
  rw [blockMass_diagonalBlockMatrix_mulVec U h, blockMass_diagonalBlockMatrix_mulVec U h]

theorem openKernelLogMassIncrements_aligned (k : ℕ) {n : ℕ} (y : Fin n → ℝ) :
    openKernelLogMassIncrements (alignedPathVector k y) = y := by
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  have hMass (b : Fin (n + 1)) : blockMass (alignedPathVector k y) b = μ b := by
    unfold alignedPathVector
    exact blockMass_alignedVector 0 _ b (pinnedProfileMass_pos_of_log _ _).le
  have h (j : Fin n) :
      openKernelLogMassIncrements (alignedPathVector k y) j = pathLogMassIncrements μ j := by
    unfold openKernelLogMassIncrements pathLogMassIncrements
    rw [hMass, hMass, Real.log_div (pinnedProfileMass_pos_of_log _ _).ne' (pinnedProfileMass_pos_of_log _ _).ne']
  exact (funext h).trans (pathLogMassIncrements_pinnedProfileMass y)

def openPinnedKernelIncrementLaw (k n : ℕ) (z : ℂ) : ProbabilityMeasure (Fin n → ℝ) :=
  ProbabilityMeasure.map (⟨openMatrixLaw (k + 1) (n + 1), inferInstance⟩ : ProbabilityMeasure (BandMatrix (k + 1) (n + 1)))
    (fun A ↦ openKernelLogMassIncrements
      (fixedKernelPinnedVector (pathKernelAnchor k n) (pinnedKernelFreeCoordinates A z (pathKernelAnchor k n))))

theorem measurable_openPinnedKernelIncrements (k n : ℕ) (z : ℂ) :
    Measurable (fun A : BandMatrix (k + 1) (n + 1) ↦ openKernelLogMassIncrements
      (fixedKernelPinnedVector (pathKernelAnchor k n) (pinnedKernelFreeCoordinates A z (pathKernelAnchor k n)))) :=
  (measurable_openKernelLogMassIncrements _ _).comp
    ((measurable_fixedKernelPinnedVector _).comp (measurable_pinnedKernelFreeCoordinates z _))

theorem lintegral_openPinnedKernelIncrementLaw {k n : ℕ} (hk : 0 < k) (z : ℂ)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let G := gaussianProjectiveChartConstant (Fintype.card (DeletedSite (pathKernelAnchor k n)))
    let C := normalizedPathGammaConstant k n * ENNReal.ofReal (kernelReferenceConstant (k + 1) n (‖z‖ ^ 2))
    G * (∫⁻ y, F y ∂(openPinnedKernelIncrementLaw k n z : Measure (Fin n → ℝ))) =
      C * ∫⁻ y, kernelActualMixtureDensity k hk z y * F y := by
  intro G C
  let H (v : BandVector (k + 1) (n + 1)) := F (openKernelLogMassIncrements v)
  have hH : Measurable H := hF.comp (measurable_openKernelLogMassIncrements _ _)
  have h := lintegral_openPinnedKernel_D2Mark hk z hH
    (fun a ha v ↦ congrArg F (openKernelLogMassIncrements_smul a ha v))
    (fun U hU v ↦ congrArg F (openKernelLogMassIncrements_unitary U hU v))
  change G * (∫⁻ y, F y ∂(openMatrixLaw (k + 1) (n + 1)).map
    (fun A ↦ openKernelLogMassIncrements (fixedKernelPinnedVector (pathKernelAnchor k n)
      (pinnedKernelFreeCoordinates A z (pathKernelAnchor k n))))) = _
  rw [lintegral_map hF (measurable_openPinnedKernelIncrements k n z)]
  change G * (∫⁻ A, H (fixedKernelPinnedVector _ (pinnedKernelFreeCoordinates A z _))
      ∂openMatrixLaw (k + 1) (n + 1)) = _
  have hR (y : Fin n → ℝ) : H (alignedPathVector k y) = F y := by
    unfold H
    rw [openKernelLogMassIncrements_aligned]
  simp_rw [hR] at h
  change _ = ∫⁻ y, (C * kernelActualMixtureDensity k hk z y) * F y at h
  simp_rw [mul_assoc] at h
  have hM : Measurable (fun y ↦ kernelActualMixtureDensity k hk z y * F y) :=
    (measurable_kernelActualMixtureDensity hk z).mul hF
  rwa [lintegral_const_mul C hM] at h

end NHBandPoisson
