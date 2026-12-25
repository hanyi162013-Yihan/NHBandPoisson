module

public import NHBandPoisson.GrowingDensityKernelDirectionalLaw
public import NHBandPoisson.GrowingDensityPinnedRadialFactor
public import NHBandPoisson.OpenKernelLogIncrementLaw

/-! The log-mass increments and the distinguished coordinate share of
the actual row-deleted kernel, expressed in the aligned Gaussian chart. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix ENNReal BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

def growingDensityDirectionalShare (r : Fin (n+1)) (o : Fin W → ℂ)
    (v : BandVector W (n+1)) : ℝ :=
  ‖star o ⬝ᵥ (fun a ↦ v (r,a))‖^2 / blockMass v r

theorem measurable_growingDensityDirectionalShare (r : Fin (n+1)) :
    Measurable (fun p : (Fin W → ℂ) × BandVector W (n+1) ↦
      growingDensityDirectionalShare r p.1 p.2) := by
  have hDot : Continuous (fun p : (Fin W → ℂ) × BandVector W (n+1) ↦
      star p.1 ⬝ᵥ (fun a ↦ p.2 (r,a))) := by
    unfold dotProduct
    apply continuous_finsetSum
    intro j _
    exact (continuous_star.comp ((continuous_apply j).comp continuous_fst)).mul
      ((continuous_apply (r,j)).comp continuous_snd)
  exact (hDot.norm.pow 2).measurable.div ((continuous_blockMass r).comp continuous_snd).measurable

theorem growingDensityDirectionalShare_basis (i : Site W (n+1)) (v : BandVector W (n+1)) :
    growingDensityDirectionalShare i.1 (Pi.single i.2 1) v = growingDensityPinShare v i := by
  unfold growingDensityDirectionalShare growingDensityPinShare
  have h : star (Pi.single i.2 (1:ℂ) : Fin W → ℂ) = Pi.single i.2 1 := by
    funext j
    by_cases hj : j = i.2 <;> simp [hj]
  rw [h, single_dotProduct]
  simp

theorem growingDensityDirectionalShare_smul (r : Fin (n+1)) (o : Fin W → ℂ)
    (v : BandVector W (n+1)) {c : ℂ} (hc : c ≠ 0) :
    growingDensityDirectionalShare r o (c • v) = growingDensityDirectionalShare r o v := by
  unfold growingDensityDirectionalShare
  have hDot : star o ⬝ᵥ (fun a ↦ (c • v) (r,a)) = c*(star o ⬝ᵥ (fun a ↦ v (r,a))) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change star o j * (c*v (r,j)) = c*(star o j*v (r,j))
    ring
  rw [hDot, norm_mul, mul_pow, blockMass_smul,
    mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))]

theorem growingDensityDirectionalShare_unitary (r : Fin (n+1))
    (U : Fin (n+1) → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b*(U b)ᴴ = 1)
    (o : Fin W → ℂ) (v : BandVector W (n+1)) :
    growingDensityDirectionalShare r (U r *ᵥ o) (diagonalBlockMatrix U *ᵥ v) =
      growingDensityDirectionalShare r o v := by
  have hAdj (b : Fin (n+1)) : (U b)ᴴ*U b = 1 := mul_eq_one_comm.mp (hU b)
  unfold growingDensityDirectionalShare
  simp only [diagonalBlockMatrix_mulVec_block, blockMass_diagonalBlockMatrix_mulVec U hAdj]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAdj,
    Matrix.one_mulVec]

theorem growingDensityDirectionalShare_aligned (r : Fin (n+1)) (e : Fin W)
    (o : Fin W → ℂ) (μ : Fin (n+1) → ℝ) (hμ : 0 < μ r) :
    growingDensityDirectionalShare r o (alignedVector e μ) = ‖o e‖^2 := by
  unfold growingDensityDirectionalShare
  have hDot : star o ⬝ᵥ (fun a ↦ alignedVector e μ (r,a)) =
      star (o e)*(Real.sqrt (μ r):ℂ) := by
    change star o ⬝ᵥ Pi.single e (Real.sqrt (μ r):ℂ) = _
    rw [dotProduct_single]
    rfl
  rw [hDot, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hμ.le, blockMass_alignedVector e μ r hμ.le, mul_div_cancel_right₀ _ hμ.ne']

private theorem fixedKernelPinnedVector_freeCoordinates_eq {m : ℕ} (A : BandMatrix W m)
    (z : ℂ) (i : Site W m) :
    fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i) = pinnedRowCandidate A z i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [fixedKernelPinnedVector_pin]
  · exact fixedKernelPinnedVector_retained i _ ⟨j,h⟩

/-- The arbitrary-pin Gaussian law of the two readouts, prior to
integrating the distinguished and transverse determinant branches. -/
theorem lintegral_growingDensityOpenPinnedKernel_increments_share (hW : 0 < W)
    (z : ℂ) (i : Site W (n+1)) (e : Fin W)
    {F : (Fin n → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, F (openKernelLogMassIncrements (pinnedRowCandidate A z i),
        growingDensityPinShare (pinnedRowCandidate A z i) i) ∂openMatrixLaw W (n+1)) =
      ∫⁻ v, (∫⁻ o, openKernelProjectedWeight z i o (alignedVector e (blockMass v)) *
        F (openKernelLogMassIncrements (alignedVector e (blockMass v)), ‖o e‖^2)
          ∂kernelSphereLaw (Fin W))
        ∂Measure.pi (fun _ : Site W (n+1) ↦ circularGaussian (1/2)) := by
  let H (p : (Fin W → ℂ) × BandVector W (n+1)) :=
    F (openKernelLogMassIncrements p.2,growingDensityDirectionalShare i.1 p.1 p.2)
  have hH : Measurable H := hF.comp (((measurable_openKernelLogMassIncrements W n).comp measurable_snd).prodMk
    (measurable_growingDensityDirectionalShare i.1))
  have h := lintegral_growingDensityOpenPinnedKernel_aligned_directionMark hW z i e hH
    (fun c hc o v ↦ by simp only [H, openKernelLogMassIncrements_smul c hc,
      growingDensityDirectionalShare_smul i.1 o v hc])
    (fun U hU o v ↦ by simp only [H, openKernelLogMassIncrements_unitary U hU,
      growingDensityDirectionalShare_unitary i.1 U hU o v])
  dsimp only [H] at h
  simp_rw [fixedKernelPinnedVector_freeCoordinates_eq, growingDensityDirectionalShare_basis] at h
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I := Site W (n+1))] with v hv
  have hMass : 0 < blockMass v i.1 := blockMass_pos_of_coords_ne_zero hW v hv i.1
  exact lintegral_congr fun o ↦ by rw [growingDensityDirectionalShare_aligned i.1 e o _ hMass]

end NHBandPoisson
