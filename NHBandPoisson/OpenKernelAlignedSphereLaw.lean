module

public import NHBandPoisson.OpenKernelProjectedEquivariance
public import NHBandPoisson.OpenKernelProjectiveLaw
public import NHBandPoisson.KernelSphereLaw
public import NHBandPoisson.KernelOmittedDirection
public import NHBandPoisson.AlignedJacobian

/-! Randomizing the omitted output direction permits alignment of every
input block before taking the mass density. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_openKernelProjectedWeight_eq_reference (hW : 0 < W) (z : ℂ)
    (i : Site W ℓ) (o : Fin W → ℂ) (ho : directionLengthSq o = 1)
    {H : BandVector W ℓ → ℝ≥0∞} (hH : Measurable H)
    (hUnitary : ∀ (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ), (∀ b, U b * (U b)ᴴ = 1) →
      ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    (∫⁻ v, openKernelProjectedWeight z i o v * H v
        ∂Measure.pi (fun _ : Site W ℓ ↦ circularGaussian (1/2))) =
      ∫⁻ v, openKernelProjectiveWeight z i v * H v
        ∂Measure.pi (fun _ : Site W ℓ ↦ circularGaussian (1/2)) := by
  obtain ⟨U,hU,hCol⟩ := exists_diagonalBlockUnitary_col i o ho
  let D := diagonalBlockMatrix U
  let ν := Measure.pi (fun _ : Site W ℓ ↦ circularGaussian (1/2))
  let F (v : BandVector W ℓ) := openKernelProjectedWeight z i o v * H v
  have hF : Measurable F := by
    have h : Measurable (fun v : BandVector W ℓ ↦ openKernelProjectedWeight z i o v) := by
      change Measurable ((fun p : (Fin W → ℂ) × BandVector W ℓ ↦ openKernelProjectedWeight z i p.1 p.2) ∘
        (fun v : BandVector W ℓ ↦ (o,v)))
      exact (measurable_openKernelProjectedWeight_joint z i).comp (measurable_const.prodMk measurable_id)
    exact h.mul hH
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hm : MeasurePreserving (fun v ↦ D *ᵥ v) ν ν :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      map_circularGaussian_pi_mulVec _ D hD⟩
  have hO : U i.1 *ᵥ (Pi.single i.2 (1 : ℂ)) = o := by
    rw [Matrix.mulVec_single]
    funext j
    have h := hCol (i.1,j)
    rw [Matrix.col_apply] at h
    simpa [D,diagonalBlockMatrix,Matrix.col_apply] using h
  change (∫⁻ v, F v ∂ν) = _
  rw [← hm.lintegral_comp hF]
  apply lintegral_congr_ae
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site W ℓ)] with v hv
  have hS (b : Fin ℓ) : 0 < openKernelNeighborMass v b :=
    (blockMass_pos_of_coords_ne_zero hW v hv b).trans_le (blockMass_le_openKernelNeighborMass v b)
  unfold F
  rw [hUnitary U hU, ← hO, openKernelProjectedWeight_unitary z i U hU,
    openKernelProjectedWeight_basis hW z i v hS]

/-- Full orthogonal projection in the last output block, averaged over an
independent unit direction. This is the actual kernel law for
block-unitary and scale-invariant observables. -/
theorem lintegral_openPinnedKernel_sphericalMark {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W)
    {H : BandVector W (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v)
    (hUnitary : ∀ (U : Fin (n+1) → Matrix (Fin W) (Fin W) ℂ), (∀ b, U b * (U b)ᴴ = 1) →
      ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    let i : Site W (n+1) := (Fin.last n,a)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) ∂openMatrixLaw W (n+1)) =
      ∫⁻ o, (∫⁻ v, openKernelProjectedWeight z i o v * H v
        ∂Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2))) ∂kernelSphereLaw (Fin W) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let ν := Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2))
  let R := ∫⁻ v, openKernelProjectiveWeight z i v * H v ∂ν
  have hL := lintegral_openPinnedKernel_projectiveMark hW z a hH hScale
  refine hL.trans ((?_ : (∫⁻ o, (∫⁻ v, openKernelProjectedWeight z i o v * H v ∂ν)
    ∂kernelSphereLaw (Fin W)) = R).symm)
  have h' : ∀ᵐ o ∂kernelSphereLaw (Fin W),
      (∫⁻ v, openKernelProjectedWeight z i o v * H v ∂ν) = R := by
    let : Nonempty (Fin W) := ⟨a⟩
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin W)] with o ho
    exact lintegral_openKernelProjectedWeight_eq_reference hW z i o ho hH hUnitary
  rw [lintegral_congr_ae h',lintegral_const,measure_univ,mul_one]

/-- After averaging the last-block direction, the Gaussian reference
depends on the input vector only through its block masses. -/
theorem lintegral_openPinnedKernel_alignedMark {n : ℕ} (hW : 0 < W) (z : ℂ) (a e : Fin W)
    {H : BandVector W (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v)
    (hUnitary : ∀ (U : Fin (n+1) → Matrix (Fin W) (Fin W) ℂ), (∀ b, U b * (U b)ᴴ = 1) →
      ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    let i : Site W (n+1) := (Fin.last n,a)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) ∂openMatrixLaw W (n+1)) =
      ∫⁻ v, (∫⁻ o, openKernelProjectedWeight z i o (alignedVector e (blockMass v)) *
        H (alignedVector e (blockMass v)) ∂kernelSphereLaw (Fin W))
        ∂Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2)) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let F (p : (Fin W → ℂ) × BandVector W (n+1)) := openKernelProjectedWeight z i p.1 p.2 * H p.2
  have hF : Measurable F := (measurable_openKernelProjectedWeight_joint z i).mul (hH.comp measurable_snd)
  have hG := lintegral_openPinnedKernel_sphericalMark hW z a hH hScale hUnitary
  refine hG.trans ?_
  change (∫⁻ o, (∫⁻ v, F (o,v) ∂Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2)))
      ∂kernelSphereLaw (Fin W)) = _
  rw [lintegral_lintegral_swap (f := fun o v ↦ F (o,v)) hF.aemeasurable]
  apply lintegral_congr
  intro v
  obtain ⟨U,hU,_,hUv⟩ := exists_diagonalBlock_mulVec_eq_aligned e v
  let T (o : Fin W → ℂ) := F (o,alignedVector e (blockMass v))
  have hT : Measurable T := by
    change Measurable (F ∘ (fun o : Fin W → ℂ ↦ (o,alignedVector e (blockMass v))))
    exact hF.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ o, F (o,v) ∂kernelSphereLaw (Fin W)) = ∫⁻ o, T o ∂kernelSphereLaw (Fin W)
  rw [← (kernelSphereLaw_measurePreserving_mulVec (U i.1) (hU i.1)).lintegral_comp hT]
  apply lintegral_congr
  intro o
  unfold T F
  rw [← hUv, openKernelProjectedWeight_unitary z i U hU, hUnitary U hU]

end NHBandPoisson
