module

public import NHBandPoisson.PointwiseSpectralSupport
public import NHBandPoisson.ScalarSpectrum

/-! The prescribed eigenvalue changes only the scalar shift of the pinned
matrix and the positive Gaussian density of its solved diagonal. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem pinnedDiagonal_at_spectralSample
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ)
    (z : ℂ) (p : PinnedDiagonalSample i) (j : Site W ℓ) :
    pinnedDiagonal (O p.2) i (pinnedDiagonalSpectralParameter i (z,p)) j=
      z-((O p.2)*ᵥringFiberVector i p.1) j/ringFiberVector i p.1 j := by
  unfold pinnedDiagonal
  rw [show pinnedDiagonalSpectralParameter i (z,p) i=z from pinnedSpectralCoordinate_symm_pin i z p.1,
    show pinnedVector i (pinnedDiagonalSpectralParameter i (z,p))=ringFiberVector i p.1 from
      pinnedVector_symm_spectral_eq_ringFiberVector i z p.1]

theorem pinnedDiagonalFiberMatrix_sub_smul
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ)
    (z : ℂ) (p : PinnedDiagonalSample i) :
    pinnedDiagonalFiberMatrix O i (z,p)-z • 1=pinnedDiagonalFiberMatrix O i (0,p) := by
  let v := ringFiberVector i p.1
  have hD (w : ℂ) : pinnedDiagonal (O p.2) i (pinnedDiagonalSpectralParameter i (w,p))=
      fun j ↦ w-((O p.2)*ᵥv) j/v j :=
    funext (pinnedDiagonal_at_spectralSample O i w p)
  change O p.2+Matrix.diagonal (pinnedDiagonal (O p.2) i (pinnedDiagonalSpectralParameter i (z,p)))-z • 1=
    O p.2+Matrix.diagonal (pinnedDiagonal (O p.2) i (pinnedDiagonalSpectralParameter i (0,p)))
  rw [hD,hD]
  ext r s
  by_cases he : r=s
  · subst s
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,zero_sub]
    ring
  · simp [he]

private theorem diagonalDensity_ne_zero (hW : 0<W) (d : BandVector W ℓ) :
    diagonalDensity W ℓ d≠0 := by
  have hσ : (6*(W:ℝ≥0))⁻¹≠0 := by positivity
  unfold diagonalDensity
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  exact mul_ne_zero (gaussianPDF_pos 0 hσ (d j).re).ne' (gaussianPDF_pos 0 hσ (d j).im).ne'

noncomputable def pinnedDiagonalSliceJacobianFactor
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ) (p : PinnedDiagonalSample i) :
    ℝ≥0∞ :=
  let x := pinnedDiagonalSpectralParameter i (0,p)
  let A := pinnedDiagonalFiberMatrix O i (0,p)
  ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2/
    ∏ j,‖pinnedVector i x j‖^2)

theorem pinnedDiagonalSliceDensity_eq_factor
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ)
    (z : ℂ) (p : PinnedDiagonalSample i) :
    pinnedDiagonalSliceDensity O i (z,p)=pinnedDiagonalSliceJacobianFactor O i p*
      diagonalDensity W ℓ (pinnedDiagonal (O p.2) i (pinnedDiagonalSpectralParameter i (z,p))) := by
  let x (w : ℂ) := pinnedDiagonalSpectralParameter i (w,p)
  let A (w : ℂ) := pinnedDiagonalFiberMatrix O i (w,p)
  let v := ringFiberVector i p.1
  have hV (w : ℂ) : pinnedVector i (x w)=v :=
    pinnedVector_symm_spectral_eq_ringFiberVector i w p.1
  have hZ (w : ℂ) : x w i=w := pinnedSpectralCoordinate_symm_pin i w p.1
  have hJ : pinnedResidualJacobianMatrix (A z) i (x z)=
      pinnedResidualJacobianMatrix (A 0) i (x 0) := by
    unfold pinnedResidualJacobianMatrix
    rw [hZ,hZ,hV,hV,zero_smul,sub_zero]
    exact congrArg (fun Q : BandMatrix W ℓ ↦ Q*pinnedTangentMatrix i-
      Matrix.vecMulVec v (Pi.single i 1)) (pinnedDiagonalFiberMatrix_sub_smul O i z p)
  let F (w : ℂ) := ENNReal.ofReal (‖(pinnedResidualJacobianMatrix (A w) i (x w)).det‖^2/
    ∏ j,‖pinnedVector i (x w) j‖^2)
  let n := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hF : F z=F 0 := by
    dsimp only [F]
    rw [hJ,hV,hV]
  change n*(F z*diagonalDensity W ℓ (pinnedDiagonal (O p.2) i (x z)))=
    (n*F 0)*diagonalDensity W ℓ (pinnedDiagonal (O p.2) i (x z))
  rw [hF,mul_assoc]

theorem pinnedDiagonalSliceDensity_eq_zero_iff (hW : 0<W)
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ)
    (z : ℂ) (p : PinnedDiagonalSample i) :
    pinnedDiagonalSliceDensity O i (z,p)=0 ↔ pinnedDiagonalSliceDensity O i (0,p)=0 := by
  rw [pinnedDiagonalSliceDensity_eq_factor,pinnedDiagonalSliceDensity_eq_factor]
  simp only [mul_eq_zero,diagonalDensity_ne_zero hW,or_false]

theorem ae_pinnedDiagonalMatrixKernel_shift_iff (hW : 0<W)
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (hPos : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠0)
    (z : ℂ) {S : Set (BandMatrix W ℓ)} (hS : MeasurableSet S) :
    (∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z,A-z • 1∈S) ↔
      ∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i 0,A∈S := by
  let T (A : BandMatrix W ℓ) := A-z • 1
  have hT : Measurable T := (continuous_id.sub continuous_const).measurable
  change (∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z,A∈T ⁻¹' S) ↔ _
  rw [ae_pinnedDiagonalMatrixKernel_mem_iff O hO i hTop z (hPos z) (hT hS),
    ae_pinnedDiagonalMatrixKernel_mem_iff O hO i hTop 0 (hPos 0) hS]
  have hPoint (p : PinnedDiagonalSample i) :
      (pinnedDiagonalSliceDensity O i (z,p)≠0 → pinnedDiagonalFiberMatrix O i (z,p)∈T ⁻¹' S) ↔
        (pinnedDiagonalSliceDensity O i (0,p)≠0 → pinnedDiagonalFiberMatrix O i (0,p)∈S) := by
    change (_≠0 → pinnedDiagonalFiberMatrix O i (z,p)-z • 1∈S) ↔ _
    rw [pinnedDiagonalFiberMatrix_sub_smul,ne_eq,pinnedDiagonalSliceDensity_eq_zero_iff hW]
  exact Filter.eventually_congr (Filter.Eventually.of_forall hPoint)

end NHBandPoisson
