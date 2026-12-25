module

public import NHBandPoisson.GrowingDensityRootAmplitude
public import NHBandPoisson.OpenKernelNormalizedMoments

/-! The two normalized cofactor branches at an arbitrary root are
mixed determinants of independent Gaussian affine-row moments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

def growingDensityRootNormalizedBasis (r : Fin (n+1)) (a : Fin W) (μ : Fin (n+1)→ℝ) :
    BandMatrix W (n+1) :=
  growingDensityRootAmplitudeBasis r a μ*growingDensityRootStandardize (r,a) (3*W)

theorem growingDensityRootNormalizedBasis_anchor (r : Fin (n+1)) (a : Fin W)
    (μ : Fin (n+1)→ℝ) :
    (Pi.single (r,a) (1:ℂ) : BandVector W (n+1)) ᵥ* growingDensityRootNormalizedBasis r a μ=
      Pi.single (r,a) 1 := by
  unfold growingDensityRootNormalizedBasis
  rw [← Matrix.vecMul_vecMul,Matrix.single_vecMul,one_smul]
  change growingDensityRootAmplitudeBasis r a μ (r,a) ᵥ* growingDensityRootStandardize (r,a) (3*W)=_
  rw [growingDensityRootAmplitudeBasis_anchorRow]
  rw [Matrix.single_vecMul,one_smul]
  funext j
  by_cases hj : j=(r,a)
  · subst j
    simp [growingDensityRootStandardize]
  · simp [growingDensityRootStandardize,Ne.symm hj]

def growingDensityRootNormalizedAffineRow (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (i : Site W (n+1)) (y : OpenKernelActive i→ℂ) : BandVector W (n+1) :=
  kernelCofactorAffineRow z (alignedVector a μ) (r,a) (r,d) i y ᵥ*
    growingDensityRootNormalizedBasis r a μ

def growingDensityRootNormalizedRowCoeff (r : Fin (n+1)) (a d : Fin W) (μ : Fin (n+1)→ℝ)
    (i c : Site W (n+1)) (k : OpenKernelActive i) : ℂ :=
  ∑ j,kernelCofactorRowCoeff (alignedVector a μ) (r,d) i j k*
    growingDensityRootNormalizedBasis r a μ j c

def growingDensityRootNormalizedRowMean (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (i c : Site W (n+1)) : ℂ :=
  (kernelCofactorRowMean z (alignedVector a μ) (r,a) (r,d) i ᵥ*
    growingDensityRootNormalizedBasis r a μ) c

theorem growingDensityRootNormalizedAffineRow_eq (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (i c : Site W (n+1)) (y : OpenKernelActive i→ℂ) :
    growingDensityRootNormalizedAffineRow r a d z μ i y c =
      gaussianRowAction (growingDensityRootNormalizedRowCoeff r a d μ i c) y+
        growingDensityRootNormalizedRowMean r a d z μ i c := by
  unfold growingDensityRootNormalizedAffineRow growingDensityRootNormalizedRowCoeff
    growingDensityRootNormalizedRowMean kernelCofactorAffineRow gaussianRowAction Matrix.vecMul dotProduct
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

def growingDensityRootNormalizedRowSecondMoment (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (i : Site W (n+1)) : BandMatrix W (n+1) :=
  Matrix.of fun c e ↦ (2*((((6*(W:ℝ≥0))⁻¹:ℝ≥0):ℝ):ℂ))*
      (∑ k : OpenKernelActive i,growingDensityRootNormalizedRowCoeff r a d μ i c k*
        conj (growingDensityRootNormalizedRowCoeff r a d μ i e k))+
    growingDensityRootNormalizedRowMean r a d z μ i c*
      conj (growingDensityRootNormalizedRowMean r a d z μ i e)

theorem integral_growingDensityRootNormalizedAffineRow (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (i c e : Site W (n+1)) :
    (∫ y,growingDensityRootNormalizedAffineRow r a d z μ i y c*
      conj (growingDensityRootNormalizedAffineRow r a d z μ i y e) ∂openKernelGaussianRows i) =
      growingDensityRootNormalizedRowSecondMoment r a d z μ i c e := by
  simp_rw [growingDensityRootNormalizedAffineRow_eq]
  unfold openKernelGaussianRows growingDensityRootNormalizedRowSecondMoment
  rw [integral_gaussianRowAffine_mul_conj]
  simp

theorem growingDensityRootNormalizedRowSecondMoment_anchor (r : Fin (n+1))
    (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) :
    growingDensityRootNormalizedRowSecondMoment r a d z μ (r,d)=coordinateMoment (r,a) 1 := by
  have h (y : OpenKernelActive ((r,d):Site W (n+1))→ℂ) :
      growingDensityRootNormalizedAffineRow r a d z μ (r,d) y=Pi.single (r,a) 1 := by
    unfold growingDensityRootNormalizedAffineRow
    have ha : kernelCofactorAffineRow z (alignedVector a μ) (r,a) (r,d) (r,d) y=
        Pi.single (r,a) 1 := by
      funext k
      simp [kernelCofactorAffineRow,kernelCofactorRowCoeff,kernelCofactorRowMean,gaussianRowAction]
    rw [ha,growingDensityRootNormalizedBasis_anchor]
  ext c e
  rw [← integral_growingDensityRootNormalizedAffineRow]
  simp_rw [h]
  by_cases hc : c=(r,a) <;> by_cases he : e=(r,a) <;>
    simp [hc,he,coordinateMoment,openKernelGaussianRows]

def growingDensityRootNormalizedRetainedMoments (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (i : DeletedSite ((r,a):Site W (n+1))) :
    Matrix (DeletedSite ((r,a):Site W (n+1))) (DeletedSite ((r,a):Site W (n+1))) ℂ :=
  (growingDensityRootNormalizedRowSecondMoment r a d z μ (Equiv.swap (r,a) (r,d) i.val)).submatrix
    Subtype.val Subtype.val

theorem determinantMoment_growingDensityRootNormalizedRetained (r : Fin (n+1))
    (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) :
    determinantMoment (growingDensityRootNormalizedRowSecondMoment r a d z μ)=
      determinantMoment (growingDensityRootNormalizedRetainedMoments r a d z μ) :=
  determinantMoment_delete_anchor _ _ _ (growingDensityRootNormalizedRowSecondMoment_anchor r a d z μ)

theorem growingDensityRootNormalizedCofactor_eq_affine (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (y : OpenKernelRows W (n+1)) :
    let R := openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix (assembleOpenKernelRowsFull y) z)
    (R*growingDensityRootNormalizedBasis r a μ).updateRow (r,d) (Pi.single (r,a) 1)=
      Matrix.of (fun i ↦ growingDensityRootNormalizedAffineRow r a d z μ i (y i)) := by
  intro R
  let T := growingDensityRootNormalizedBasis r a μ
  let p : BandVector W (n+1) := Pi.single (r,a) 1
  have h : R.updateRow (r,d) p*T=(R*T).updateRow (r,d) p := by
    rw [Matrix.updateRow_mul,growingDensityRootNormalizedBasis_anchor]
  change (R*T).updateRow (r,d) p=_
  rw [← h]
  have hraw : R.updateRow (r,d) p =
      Matrix.of (fun i ↦ kernelCofactorAffineRow z (alignedVector a μ) (r,a) (r,d) i (y i)) :=
    openKernelFullResidual_updateRow_eq_affine z (alignedVector a μ) (r,a) (r,d) y
  rw [hraw]
  ext i c
  rw [Matrix.mul_apply_eq_vecMul]
  rfl

/-- The actual normalized cofactor expectation at an arbitrary root is
the mixed determinant of its retained normalized affine row moments. -/
theorem lintegral_growingDensityRootNormalizedCofactor_eq_determinantMoment
    (r : Fin (n+1)) (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) :
    let R (A : BandMatrix W (n+1)) :=
      openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z)*
        growingDensityRootNormalizedBasis r a μ
    (∫⁻ A,ENNReal.ofReal (‖kernelAnchoredRowCofactor (R A) (r,a) d‖^2) ∂openMatrixLaw W (n+1))=
      ENNReal.ofReal (determinantMoment (growingDensityRootNormalizedRetainedMoments r a d z μ)).re := by
  intro R
  let i : Site W (n+1) := (r,a)
  let j : Site W (n+1) := (r,d)
  let ν (s : Site W (n+1)) := openKernelGaussianRows s
  let row := growingDensityRootNormalizedAffineRow r a d z μ
  let : ∀ s, SigmaFinite (ν s) := fun _ ↦ by unfold ν openKernelGaussianRows; infer_instance
  let F (A : BandMatrix W (n+1)) := ENNReal.ofReal (‖(R A).adjugate i j‖^2)
  have hR : Continuous R := ((continuous_openKernelFullResidual _).comp
    (continuous_shiftedBandMatrix z)).mul continuous_const
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_adjugate_apply i j).comp hR).norm.pow 2).measurable
  have hI (s c e : Site W (n+1)) :
      Integrable (fun y ↦ row s y c*conj (row s y e)) (ν s) := by
    simp only [row,growingDensityRootNormalizedAffineRow_eq,ν,openKernelGaussianRows]
    exact integrable_gaussianRowAffine_mul_conj (6*(W:ℝ≥0))⁻¹ _ _ _ _
  have hstep (y : OpenKernelRows W (n+1)) :
      F (assembleOpenKernelRowsFull y)=ENNReal.ofReal (‖(Matrix.of (fun s ↦ row s (y s))).det‖^2) := by
    unfold F
    rw [Matrix.adjugate_apply]
    exact congrArg (fun B : BandMatrix W (n+1) ↦ ENNReal.ofReal (‖B.det‖^2))
      (growingDensityRootNormalizedCofactor_eq_affine r a d z μ y)
  change (∫⁻ A,F A ∂openMatrixLaw W (n+1))=_
  rw [openMatrixLaw_map_rowsFull,lintegral_map hF continuous_assembleOpenKernelRowsFull.measurable]
  simp_rw [hstep]
  unfold openKernelRowsLaw
  simp_rw [entryLaw_eq_circularGaussian]
  change (∫⁻ y : OpenKernelRows W (n+1),ENNReal.ofReal (‖(Matrix.of (fun s ↦ row s (y s))).det‖^2)
    ∂Measure.pi ν)=_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_det_sq_of_integrable_rowMoments ν row hI)
    (ae_of_all _ (fun _ ↦ sq_nonneg _))]
  have hMoment := integral_norm_det_sq_eq_determinantMoment ν row hI
  rw [integral_complex_ofReal] at hMoment
  have hm (s : Site W (n+1)) : Matrix.of (fun c e ↦ ∫ y,row s y c*conj (row s y e) ∂ν s)=
      growingDensityRootNormalizedRowSecondMoment r a d z μ s := by
    ext c e
    exact integral_growingDensityRootNormalizedAffineRow r a d z μ s c e
  rw [← determinantMoment_growingDensityRootNormalizedRetained]
  exact congrArg ENNReal.ofReal (congrArg Complex.re (by simpa only [hm] using hMoment))

end NHBandPoisson
