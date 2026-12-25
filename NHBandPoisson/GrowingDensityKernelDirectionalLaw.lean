module

public import NHBandPoisson.GrowingDensityOpenKernelProjective
public import NHBandPoisson.OpenKernelAlignedSphereLaw

/-! A mark can depend on the missing output direction if it rotates
together with the input vector. This retains the pinned coordinate share
when the block vectors are aligned. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix ENNReal ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem lintegral_growingDensityProjectedWeight_direction_eq_basis (hW : 0 < W) (z : ℂ)
    (i : Site W n) (o : Fin W → ℂ) (ho : directionLengthSq o = 1)
    {H : (Fin W → ℂ) × BandVector W n → ℝ≥0∞} (hH : Measurable H)
    (hUnitary : ∀ (U : Fin n → Matrix (Fin W) (Fin W) ℂ), (∀ b, U b * (U b)ᴴ = 1) →
      ∀ o v, H (U i.1 *ᵥ o,diagonalBlockMatrix U *ᵥ v) = H (o,v)) :
    let a := Pi.single i.2 (1:ℂ)
    (∫⁻ v, openKernelProjectedWeight z i o v * H (o,v)
        ∂Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2))) =
      ∫⁻ v, openKernelProjectiveWeight z i v * H (a,v)
        ∂Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2)) := by
  intro a
  obtain ⟨U,hU,hCol⟩ := exists_diagonalBlockUnitary_col i o ho
  let D := diagonalBlockMatrix U
  let ν := Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2))
  let F (v : BandVector W n) := openKernelProjectedWeight z i o v * H (o,v)
  have hF : Measurable F := by
    have hG : Measurable (fun p : (Fin W → ℂ) × BandVector W n ↦
        openKernelProjectedWeight z i p.1 p.2*H p) :=
      (measurable_openKernelProjectedWeight_joint z i).mul hH
    change Measurable ((fun p : (Fin W → ℂ) × BandVector W n ↦
        openKernelProjectedWeight z i p.1 p.2*H p) ∘ (fun v : BandVector W n ↦ (o,v)))
    exact hG.comp (measurable_const.prodMk measurable_id)
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hm : MeasurePreserving (fun v ↦ D *ᵥ v) ν ν :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      map_circularGaussian_pi_mulVec _ D hD⟩
  have hO : U i.1 *ᵥ a = o := by
    dsimp only [a]
    rw [Matrix.mulVec_single]
    funext j
    have h := hCol (i.1,j)
    rw [Matrix.col_apply] at h
    simpa [D,diagonalBlockMatrix,Matrix.col_apply] using h
  change (∫⁻ v, F v ∂ν) = _
  rw [← hm.lintegral_comp hF]
  apply lintegral_congr_ae
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site W n)] with v hv
  have hS (b : Fin n) : 0 < openKernelNeighborMass v b :=
    (blockMass_pos_of_coords_ne_zero hW v hv b).trans_le (blockMass_le_openKernelNeighborMass v b)
  unfold F D
  rw [← hO, hUnitary U hU, openKernelProjectedWeight_unitary z i U hU]
  exact congrArg (fun x ↦ x*H (a,v)) (openKernelProjectedWeight_basis hW z i v hS)

theorem lintegral_growingDensityOpenPinnedKernel_aligned_directionMark
    (hW : 0 < W) (z : ℂ) (i : Site W n) (e : Fin W)
    {H : (Fin W → ℂ) × BandVector W n → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ o v, H (o,c • v) = H (o,v))
    (hUnitary : ∀ (U : Fin n → Matrix (Fin W) (Fin W) ℂ), (∀ b, U b * (U b)ᴴ = 1) →
      ∀ o v, H (U i.1 *ᵥ o,diagonalBlockMatrix U *ᵥ v) = H (o,v)) :
    let a := Pi.single i.2 (1:ℂ)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (a,fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) ∂openMatrixLaw W n) =
      ∫⁻ v, (∫⁻ o, openKernelProjectedWeight z i o (alignedVector e (blockMass v)) *
        H (o,alignedVector e (blockMass v)) ∂kernelSphereLaw (Fin W))
        ∂Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2)) := by
  intro a
  let ν := Measure.pi (fun _ : Site W n ↦ circularGaussian (1/2))
  let ρ := kernelSphereLaw (Fin W)
  let R := ∫⁻ v, openKernelProjectiveWeight z i v * H (a,v) ∂ν
  let F (p : (Fin W → ℂ) × BandVector W n) := openKernelProjectedWeight z i p.1 p.2 * H p
  have hF : Measurable F := (measurable_openKernelProjectedWeight_joint z i).mul hH
  have hL := lintegral_growingDensityOpenPinnedKernel_projectiveMark hW z i
    (H := fun v ↦ H (a,v)) (hH.comp (measurable_const.prodMk measurable_id))
    (fun c hc v ↦ hScale c hc a v)
  refine hL.trans ?_
  have hSphere : (∫⁻ o, (∫⁻ v, F (o,v) ∂ν) ∂ρ) = R := by
    have hh : ∀ᵐ o ∂ρ, (∫⁻ v, F (o,v) ∂ν) = R := by
      let : Nonempty (Fin W) := ⟨i.2⟩
      filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin W)] with o ho
      exact lintegral_growingDensityProjectedWeight_direction_eq_basis hW z i o ho hH hUnitary
    rw [lintegral_congr_ae hh, lintegral_const, measure_univ, mul_one]
  change R = ∫⁻ v, (∫⁻ o, F (o,alignedVector e (blockMass v)) ∂ρ) ∂ν
  rw [← hSphere, lintegral_lintegral_swap (f := fun o v ↦ F (o,v)) hF.aemeasurable]
  apply lintegral_congr
  intro v
  obtain ⟨U,hU,_,hUv⟩ := exists_diagonalBlock_mulVec_eq_aligned e v
  let T (o : Fin W → ℂ) := F (o,alignedVector e (blockMass v))
  have hT : Measurable T := hF.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ o, F (o,v) ∂ρ) = ∫⁻ o, T o ∂ρ
  rw [← (kernelSphereLaw_measurePreserving_mulVec (U i.1) (hU i.1)).lintegral_comp hT]
  apply lintegral_congr
  intro o
  unfold T F
  rw [← hUv, openKernelProjectedWeight_unitary z i U hU, hUnitary U hU]

end NHBandPoisson
