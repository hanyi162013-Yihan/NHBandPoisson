module

public import NHBandPoisson.OpenKernelAlignedGammaLaw
public import NHBandPoisson.OpenKernelAlignedMassScale
public import NHBandPoisson.PinnedGammaProfile
public import NHBandPoisson.OpenPathIncrementMeasure

/-! The actual kernel law in free neighboring log-mass coordinates. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

theorem measurable_pinnedGammaProfileDensity (k n : ℕ) :
    Measurable (pinnedGammaProfileDensity k n) := by
  let m := (k+1)*(n+1)
  let D (x : Fin n → ℝ) := ∑ b, pinnedProfileMass x b
  have hD : Continuous D := continuous_finsetSum _
    (fun b _ ↦ (continuous_apply b).comp continuous_pinnedProfileMass)
  have hE : Measurable (fun x : Fin n → ℝ ↦ Real.exp (((k+1 : ℕ) : ℝ)* ∑ j, x j)) := by fun_prop
  have hP : Measurable (fun x : Fin n → ℝ ↦ (D x)⁻¹^m) := (hD.measurable.inv).pow_const m
  exact measurable_const.mul (ENNReal.measurable_ofReal.comp (hE.mul hP))

/-- An exact Lebesgue integral in the independent path increments for
every scale-invariant, block-unitary-invariant mark of the kernel line. -/
theorem lintegral_openPinnedKernel_alignedIncrementMark {k n : ℕ} (z : ℂ) (a e : Fin (k+1))
    {H : BandVector (k+1) (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v)
    (hUnitary : ∀ (U : Fin (n+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      (∀ b, U b * (U b)ᴴ = 1) → ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    let i : Site (k+1) (n+1) := (Fin.last n,a)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) ∂openMatrixLaw (k+1) (n+1)) =
      ∫⁻ y, pinnedGammaProfileDensity k n (openPathCumulativeLog y) *
        ∫⁻ o, openKernelProjectedWeight z i o (alignedVector e (pinnedProfileMass (openPathCumulativeLog y))) *
          H (alignedVector e (pinnedProfileMass (openPathCumulativeLog y))) ∂kernelSphereLaw (Fin (k+1)) := by
  let i : Site (k+1) (n+1) := (Fin.last n,a)
  let Q := (Fin (n+1) → ℝ) × (Fin (k+1) → ℂ)
  let F (p : Q) := openKernelProjectedWeight z i p.2 (alignedVector e p.1) * H (alignedVector e p.1)
  let G (μ : Fin (n+1) → ℝ) := ∫⁻ o, F (μ,o) ∂kernelSphereLaw (Fin (k+1))
  have hA : Measurable (fun p : Q ↦ alignedVector e p.1) :=
    (continuous_alignedVector e).measurable.comp measurable_fst
  have hF : Measurable F :=
    ((measurable_openKernelProjectedWeight_joint z i).comp (measurable_snd.prodMk hA)).mul (hH.comp hA)
  have hG : Measurable G := hF.lintegral_prod_right'
  have hS (s : ℝ) (hs : 0 < s) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) : G (s • μ) = G μ :=
    lintegral_openKernelAlignedWeight_smul_mass (by omega) z i e hs μ hμ hScale
  have hP : Measurable (fun x : Fin n → ℝ ↦ pinnedGammaProfileDensity k n x * G (pinnedProfileMass x)) :=
    (measurable_pinnedGammaProfileDensity k n).mul (hG.comp continuous_pinnedProfileMass.measurable)
  refine (lintegral_openPinnedKernel_alignedGammaMark z a e hH hScale hUnitary).trans ?_
  refine (lintegral_pinnedGammaProfile k n hG hS).trans ?_
  exact ((measurePreserving_openPathCumulativeLog n).lintegral_comp hP).symm

end NHBandPoisson
