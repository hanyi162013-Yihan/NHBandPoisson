module

public import NHBandPoisson.OpenKernelAlignedSphereLaw
public import NHBandPoisson.GaussianBlockMassLaw

/-! The aligned kernel integral as a product of independent gamma
masses and one independent spherical output direction. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators ENNReal NNReal

namespace NHBandPoisson

theorem lintegral_openPinnedKernel_alignedGammaMark {k n : ℕ} (z : ℂ) (a e : Fin (k+1))
    {H : BandVector (k+1) (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v)
    (hUnitary : ∀ (U : Fin (n+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      (∀ b, U b * (U b)ᴴ = 1) → ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    let i : Site (k+1) (n+1) := (Fin.last n,a)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) ∂openMatrixLaw (k+1) (n+1)) =
      ∫⁻ μ, (∫⁻ o, openKernelProjectedWeight z i o (alignedVector e μ) * H (alignedVector e μ)
        ∂kernelSphereLaw (Fin (k+1))) ∂Measure.pi (fun _ : Fin (n+1) ↦ gammaMeasure (k+1) 1) := by
  let i : Site (k+1) (n+1) := (Fin.last n,a)
  let F (p : (Fin (n+1) → ℝ) × (Fin (k+1) → ℂ)) :=
    openKernelProjectedWeight z i p.2 (alignedVector e p.1) * H (alignedVector e p.1)
  have hA : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (k+1) → ℂ) ↦ alignedVector e p.1) :=
    (continuous_alignedVector e).measurable.comp measurable_fst
  have hF : Measurable F :=
    ((measurable_openKernelProjectedWeight_joint z i).comp (measurable_snd.prodMk hA)).mul (hH.comp hA)
  let G (μ : Fin (n+1) → ℝ) := ∫⁻ o, F (μ,o) ∂kernelSphereLaw (Fin (k+1))
  have hG : Measurable G := hF.lintegral_prod_right'
  have hb : Measurable (blockMass (W := k+1) (ℓ := n+1)) :=
    measurable_pi_iff.mpr fun b ↦ (continuous_blockMass b).measurable
  refine (lintegral_openPinnedKernel_alignedMark (by omega) z a e hH hScale hUnitary).trans ?_
  change (∫⁻ v, G (blockMass v) ∂Measure.pi (fun _ : Site (k+1) (n+1) ↦ circularGaussian (1/2))) =
    ∫⁻ μ, G μ ∂Measure.pi (fun _ : Fin (n+1) ↦ gammaMeasure (k+1) 1)
  rw [← lintegral_map hG hb,standardGaussianBlockMasses_map]

end NHBandPoisson
