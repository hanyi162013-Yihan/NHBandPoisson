module

public import NHBandPoisson.OpenKernelIncrementDensity
public import NHBandPoisson.KernelThetaCofactorLaw

/-! The exact phase-averaged Gibbs law in free path increments. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

noncomputable def alignedPathVector (k : ℕ) {n : ℕ} (y : Fin n → ℝ) :
    BandVector (k+1) (n+1) :=
  alignedVector 0 (pinnedProfileMass (openPathCumulativeLog y))

abbrev pathKernelAnchor (k n : ℕ) : Site (k+1) (n+1) := (Fin.last n,0)

noncomputable def alignedPathCofactors (k : ℕ) {n : ℕ} (z : ℂ)
    (y : Fin n → ℝ) (A : BandMatrix (k+1) (n+1)) : Fin (k+1) → ℂ :=
  kernelAnchoredRowCofactor (openKernelFullResidual (alignedPathVector k y) (shiftedBandMatrix A z))
    (pathKernelAnchor k n)

theorem continuous_alignedPathCofactors (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ) :
    Continuous (alignedPathCofactors k z y) := by
  apply continuous_pi
  intro d
  exact (continuous_adjugate_apply (pathKernelAnchor k n) (Fin.last n,d)).comp
    ((continuous_openKernelFullResidual _).comp (continuous_shiftedBandMatrix z))

noncomputable def alignedPathAngleFactor (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  let i := pathKernelAnchor k n
  let Q := openKernelEnergyCoefficient (‖z‖^2) θ i
  ENNReal.ofReal (openKernelThetaConstant z i θ * Real.exp (-((k+1 : ℕ) : ℝ) * openPathPotential Q y))

noncomputable def alignedPathCofactorMixture (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  let a := alignedPathCofactors k z y
  ENNReal.ofReal θ * (∫⁻ A, ENNReal.ofReal (‖a A 0‖^2) ∂openMatrixLaw (k+1) (n+1)) +
    ((k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-θ)) *
      ∫⁻ A, ENNReal.ofReal (∑ j : Fin k, ‖a A j.succ‖^2) ∂openMatrixLaw (k+1) (n+1)

theorem measurable_alignedPathAngleFactor (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ) :
    Measurable (alignedPathAngleFactor k z y) := by
  let i := pathKernelAnchor k n
  let Q (θ : ℝ) := openKernelEnergyCoefficient (‖z‖^2) θ i
  have hQ (b : Fin (n+1)) : Continuous (fun θ ↦ Q θ b) := by
    unfold Q openKernelEnergyCoefficient
    split <;> fun_prop
  have hC : Continuous (openKernelThetaConstant z i) := by
    unfold openKernelThetaConstant
    have hs : Continuous (fun θ ↦ ∑ b, Q θ b) := continuous_finsetSum _ (fun b _ ↦ hQ b)
    exact continuous_const.mul ((hs.const_mul (-(k+1 : ℕ))).rexp)
  have hV : Continuous (fun θ ↦ openPathPotential (Q θ) y) := by
    unfold openPathPotential
    apply continuous_finsetSum
    intro b _
    unfold ratioEnergy
    exact continuous_const.add ((hQ b).mul_const _)
  exact ENNReal.measurable_ofReal.comp ((hC.mul ((hV.const_mul _).rexp)).measurable)

theorem alignedPathProjectedWeight_eq_thetaGibbs (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ)
    (o : Fin (k+1) → ℂ) (ho : directionLengthSq o = 1) :
    pinnedGammaProfileDensity k n (openPathCumulativeLog y) *
        openKernelProjectedWeight z (pathKernelAnchor k n) o (alignedPathVector k y) =
      (kernelGammaNormalization k n * ENNReal.ofReal (openPathVertexRatio y (Fin.last n))) *
        (alignedPathAngleFactor k z y (‖o 0‖^2) *
          ∫⁻ A, ENNReal.ofReal (‖∑ d, alignedPathCofactors k z y A d * o d‖^2)
            ∂openMatrixLaw (k+1) (n+1)) := by
  let i := pathKernelAnchor k n
  let x := openPathCumulativeLog y
  let μ := pinnedProfileMass x
  let v := alignedPathVector k y
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log x b
  have hB : blockMass v = μ := funext fun b ↦ blockMass_alignedVector _ _ _ (hμ b).le
  have hS : openKernelNeighborMass v i.1 / μ i.1 = openPathVertexRatio y i.1 := by
    rw [← hB,openKernelNeighborMass_div_eq_openPathVertexRatio v (fun b ↦ by rw [hB]; exact hμ b),
      hB,pathLogMassIncrements_pinnedProfileMass]
  have hV : openKernelEnergyWithOmission (‖z‖^2) (‖o 0‖^2) i v =
      openPathPotential (openKernelEnergyCoefficient (‖z‖^2) (‖o 0‖^2) i) y := by
    rw [openKernelEnergyWithOmission_eq_openPathPotential _ _ i v (fun b ↦ by rw [hB]; exact hμ b),
      hB,pathLogMassIncrements_pinnedProfileMass]
  change pinnedGammaProfileDensity k n x * openKernelProjectedWeight z i o v = _
  refine (pinnedGammaProfileDensity_mul_projectedWeight z 0 x o ho).trans ?_
  change kernelGammaNormalization k n *
    ENNReal.ofReal (openKernelThetaConstant z i (‖o 0‖^2) *
      (openKernelNeighborMass v i.1 / μ i.1) *
      Real.exp (-((k+1 : ℕ) : ℝ)*openKernelEnergyWithOmission (‖z‖^2) (‖o 0‖^2) i v)) * _ = _
  rw [hS,hV]
  have hPos : 0 ≤ openPathVertexRatio y i.1 := (openPathVertexRatio_pos y i.1).le
  let C := openKernelThetaConstant z i (‖o 0‖^2)
  let E := Real.exp (-((k+1 : ℕ) : ℝ) *
    openPathPotential (openKernelEnergyCoefficient (‖z‖^2) (‖o 0‖^2) i) y)
  rw [show C * openPathVertexRatio y i.1 * E = openPathVertexRatio y i.1 * (C*E) by ring,
    ENNReal.ofReal_mul hPos]
  change kernelGammaNormalization k n * (ENNReal.ofReal (openPathVertexRatio y i.1) *
    alignedPathAngleFactor k z y (‖o 0‖^2)) * _ = _
  ac_rfl

/-- The exact phase average leaves one distinguished cofactor and its
transverse companions, weighted by the terminal angle. -/
theorem lintegral_alignedPathThetaGibbs (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ) :
    pinnedGammaProfileDensity k n (openPathCumulativeLog y) *
      (∫⁻ o, openKernelProjectedWeight z (pathKernelAnchor k n) o (alignedPathVector k y)
        ∂kernelSphereLaw (Fin (k+1))) =
      (kernelGammaNormalization k n * ENNReal.ofReal (openPathVertexRatio y (Fin.last n))) *
        ∫⁻ θ, alignedPathAngleFactor k z y θ * alignedPathCofactorMixture k z y θ ∂kernelThetaLaw k := by
  let ν := kernelSphereLaw (Fin (k+1))
  let i := pathKernelAnchor k n
  let v := alignedPathVector k y
  let g := alignedPathAngleFactor k z y
  let a := alignedPathCofactors k z y
  let c := kernelGammaNormalization k n * ENNReal.ofReal (openPathVertexRatio y (Fin.last n))
  let W (o : Fin (k+1) → ℂ) := openKernelProjectedWeight z i o v
  let F (o : Fin (k+1) → ℂ) := g (‖o 0‖^2) *
    ∫⁻ A, ENNReal.ofReal (‖∑ d, a A d * o d‖^2) ∂openMatrixLaw (k+1) (n+1)
  have hW : Measurable W := by
    change Measurable ((fun p : (Fin (k+1) → ℂ) × BandVector (k+1) (n+1) ↦
      openKernelProjectedWeight z i p.1 p.2) ∘ (fun o ↦ (o,v)))
    exact (measurable_openKernelProjectedWeight_joint z i).comp (measurable_id.prodMk measurable_const)
  have hg : Measurable g := measurable_alignedPathAngleFactor k z y
  have hF : Measurable F := by
    apply (hg.comp (by fun_prop)).mul
    have hT : Measurable (fun p : (Fin (k+1) → ℂ) × BandMatrix (k+1) (n+1) ↦
        ENNReal.ofReal (‖∑ d, a p.2 d * p.1 d‖^2)) := by
      apply ENNReal.measurable_ofReal.comp
      refine (Finset.measurable_sum _ fun d _ ↦ ?_).norm.pow_const 2
      exact (((continuous_apply d).comp (continuous_alignedPathCofactors k z y)).measurable.comp
        measurable_snd).mul ((measurable_pi_apply d).comp measurable_fst)
    exact hT.lintegral_prod_right'
  change pinnedGammaProfileDensity k n (openPathCumulativeLog y) * (∫⁻ o, W o ∂ν) = _
  rw [← lintegral_const_mul _ hW]
  have he : ∀ᵐ o ∂ν, pinnedGammaProfileDensity k n (openPathCumulativeLog y) * W o = c * F o := by
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin (k+1))] with o ho
    exact alignedPathProjectedWeight_eq_thetaGibbs k z y o ho
  rw [lintegral_congr_ae he,lintegral_const_mul _ hF]
  exact congrArg (fun s : ℝ≥0∞ ↦ c*s)
    (lintegral_kernelTheta_cofactor_expectation (openMatrixLaw (k+1) (n+1)) g hg
      (continuous_alignedPathCofactors k z y).measurable)

/-- Integrate any scale- and block-rotation-invariant mark against the
actual kernel law using the phase-averaged increment density. -/
theorem lintegral_openPinnedKernel_thetaGibbsMark {k n : ℕ} (z : ℂ)
    {H : BandVector (k+1) (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v)
    (hUnitary : ∀ (U : Fin (n+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      (∀ b, U b * (U b)ᴴ = 1) → ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    let i := pathKernelAnchor k n
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
        (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i))
          ∂openMatrixLaw (k+1) (n+1)) =
      ∫⁻ y, ((kernelGammaNormalization k n * ENNReal.ofReal (openPathVertexRatio y (Fin.last n))) *
        (∫⁻ θ, alignedPathAngleFactor k z y θ * alignedPathCofactorMixture k z y θ
          ∂kernelThetaLaw k)) * H (alignedPathVector k y) := by
  refine (lintegral_openPinnedKernel_alignedIncrementMark z 0 0 hH hScale hUnitary).trans ?_
  apply lintegral_congr
  intro y
  let W (o : Fin (k+1) → ℂ) := openKernelProjectedWeight z (pathKernelAnchor k n) o (alignedPathVector k y)
  have hW : Measurable W := by
    change Measurable ((fun p : (Fin (k+1) → ℂ) × BandVector (k+1) (n+1) ↦
      openKernelProjectedWeight z (pathKernelAnchor k n) p.1 p.2) ∘ (fun o ↦ (o,alignedPathVector k y)))
    exact (measurable_openKernelProjectedWeight_joint z _).comp (measurable_id.prodMk measurable_const)
  change pinnedGammaProfileDensity k n (openPathCumulativeLog y) *
    (∫⁻ o, W o * H (alignedPathVector k y) ∂kernelSphereLaw (Fin (k+1))) = _
  rw [lintegral_mul_const _ hW, ← mul_assoc]
  exact congrArg (fun q : ℝ≥0∞ ↦ q * H (alignedPathVector k y)) (lintegral_alignedPathThetaGibbs k z y)

end NHBandPoisson
