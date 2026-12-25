module

public import NHBandPoisson.OpenRightCofactorComparison
public import NHBandPoisson.RankOneGaussianCompensation
public import NHBandPoisson.SpectralVariancePerturbation
public import NHBandPoisson.AlignedAmplitudeParameters

/-! The ordinary-path spectral-column determinant is a product of
independent affine rows. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openRightAffineRowLinear (v : BandVector W ℓ) (i r : Site W ℓ) :
    Matrix (Site W ℓ) (OpenKernelActive r) ℂ :=
  Matrix.of fun c j ↦ if c=i then 0 else if h : OpenAdjacent r.1 c.1 then
    gaussianResidualCoefficients (fun q : OpenKernelActive r ↦ v q.val) ⟨c,h⟩ j else 0

noncomputable def openRightAffineRowAnchor (v : BandVector W ℓ) (i r : Site W ℓ) : BandVector W ℓ :=
  Pi.single i (v r)

noncomputable def openRightAffineRowOffset (v : BandVector W ℓ) (z : ℂ) (i r : Site W ℓ) : BandVector W ℓ :=
  openRightAffineRowAnchor v i r - z • (openRightAffineRowLinear v i r).col (openKernelDiagonalLabel r)

noncomputable def openRightAffineRow (v : BandVector W ℓ) (z : ℂ) (i r : Site W ℓ)
    (x : OpenKernelActive r → ℂ) (c : Site W ℓ) : ℂ :=
  gaussianRowAction (openRightAffineRowLinear v i r c) x+openRightAffineRowOffset v z i r c

theorem updatedColumn_openKernelFullResidual_eq_affine (v : BandVector W ℓ) (z : ℂ) (i : Site W ℓ)
    (y : OpenKernelRows W ℓ) :
    (openKernelFullResidual v (shiftedBandMatrix (assembleOpenKernelRowsFull y) z)).updateCol i v =
      Matrix.of (fun r ↦ openRightAffineRow v z i r (y r)) := by
  ext r c
  by_cases hi : c=i
  · subst c
    simp [openRightAffineRow,openRightAffineRowOffset,openRightAffineRowAnchor,
      openRightAffineRowLinear,Matrix.col_apply,gaussianRowAction]
  · rw [Matrix.updateCol_ne hi]
    by_cases hc : OpenAdjacent r.1 c.1
    · let j : OpenKernelActive r := ⟨c,hc⟩
      let d := openKernelDiagonalLabel r
      let a (k : OpenKernelActive r) := v k.val
      let g := gaussianResidualCoefficients a j
      have hRow : (fun k : OpenKernelActive r ↦
          shiftedBandMatrix (assembleOpenKernelRowsFull y) z r k.val)=y r-z • Pi.single d 1 := by
        funext k
        have hk : k.val=r ↔ k=d := ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
        by_cases hkd : k=d
        · subst k
          have hrr : OpenAdjacent r.1 r.1 := Or.inl rfl
          simp [shiftedBandMatrix,assembleOpenKernelRowsFull,d,openKernelDiagonalLabel,hrr]
        · have hkr : k.val≠r := fun h ↦ hkd (hk.mp h)
          simp [shiftedBandMatrix,assembleOpenKernelRowsFull,k.property,hkd,Ne.symm hkr]
      have hAct : gaussianRowAction g (y r-z • Pi.single d 1)=gaussianRowAction g (y r)-z*g d := by
        rw [show gaussianRowAction g (y r-z • Pi.single d 1)=
          gaussianRowAction g (y r)-z*gaussianRowAction g (Pi.single d 1) by
            unfold gaussianRowAction
            simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
              Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro q _
            ring]
        unfold gaussianRowAction
        simp [Pi.single_apply,mul_ite,Finset.sum_ite_eq']
      change openKernelFullResidual v (shiftedBandMatrix (assembleOpenKernelRowsFull y) z) r j.val=_
      rw [openKernelFullResidual_active,hRow,gaussianRowResidual_eq_action,hAct]
      change _=openRightAffineRow v z i r (y r) c
      have hCoeff : openRightAffineRowLinear v i r c=g := by
        funext q
        simp [openRightAffineRowLinear,hi,hc,g,a,j]
      rw [openRightAffineRow,hCoeff]
      have hOffset : openRightAffineRowOffset v z i r c=-(z*g d) := by
        simp only [openRightAffineRowOffset,Pi.sub_apply,openRightAffineRowAnchor,
          Pi.single_eq_of_ne hi,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,zero_sub]
        exact congrArg (fun b : OpenKernelActive r → ℂ ↦ -(z*b d)) hCoeff
      rw [hOffset]
      rfl
    · have hne : r≠c := fun he ↦ hc (Or.inl (congrArg Prod.fst he))
      have hz : shiftedBandMatrix (assembleOpenKernelRowsFull y) z r c=0 := by
        simp [shiftedBandMatrix,assembleOpenKernelRowsFull,hc,hne]
      rw [openKernelFullResidual_off_support _ _ hz hc]
      simp [openRightAffineRow,openRightAffineRowOffset,openRightAffineRowAnchor,
        openRightAffineRowLinear,Matrix.col_apply,hi,hc,gaussianRowAction]

noncomputable def openRightAffineRowMoment (v : BandVector W ℓ) (z : ℂ) (i r : Site W ℓ) :
    BandMatrix W ℓ :=
  let A := openRightAffineRowLinear v i r
  let m := openRightAffineRowOffset v z i r
  entryVariance W • (A*Aᴴ)+Matrix.vecMulVec m (star m)

theorem lintegral_openRightSpectralColumn_eq_moment (v : BandVector W ℓ) (z : ℂ) (i : Site W ℓ) :
    (∫⁻ A, ENNReal.ofReal (‖((openKernelFullResidual v (shiftedBandMatrix A z)).updateCol i v).det‖^2)
      ∂openMatrixLaw W ℓ)=ENNReal.ofReal (determinantMoment (openRightAffineRowMoment v z i)).re := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let ν := fun r : Site W ℓ ↦ Measure.pi (fun _ : OpenKernelActive r ↦ circularGaussian σ)
  let row := openRightAffineRow v z i
  let Y (A : BandMatrix W ℓ) := openKernelFullResidual v (shiftedBandMatrix A z)
  let F (A : BandMatrix W ℓ) := ENNReal.ofReal (‖((Y A).updateCol i v).det‖^2)
  have hY : Continuous Y := (continuous_openKernelFullResidual v).comp (continuous_shiftedBandMatrix z)
  have hU : Continuous (fun A : BandMatrix W ℓ ↦ (Y A).updateCol i v) := by
    apply continuous_matrix
    intro r c
    by_cases hi : c=i
    · subst c
      simp only [Matrix.updateCol_self]
      exact continuous_const
    · simp only [Matrix.updateCol_ne hi]
      exact hY.matrix_elem _ _
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hU.matrix_det.norm.pow 2).measurable
  have hI (r c d : Site W ℓ) : Integrable (fun y ↦ row r y c*conj (row r y d)) (ν r) :=
    integrable_gaussianRowAffine_mul_conj σ _ _ _ _
  have hStep (y : OpenKernelRows W ℓ) : F (assembleOpenKernelRowsFull y)=
      ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2) := by
    unfold F Y
    rw [updatedColumn_openKernelFullResidual_eq_affine]
  change (∫⁻ A, F A ∂openMatrixLaw W ℓ)=_
  rw [openMatrixLaw_map_rowsFull,lintegral_map hF continuous_assembleOpenKernelRowsFull.measurable]
  simp_rw [hStep]
  unfold openKernelRowsLaw
  simp_rw [entryLaw_eq_circularGaussian]
  change (∫⁻ y : OpenKernelRows W ℓ, ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2)
    ∂Measure.pi ν)=_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_det_sq_of_integrable_rowMoments ν row hI)
    (ae_of_all _ (fun _ ↦ sq_nonneg _))]
  have hr := integral_norm_det_sq_eq_determinantMoment ν row hI
  rw [integral_complex_ofReal] at hr
  have hm (r : Site W ℓ) : Matrix.of (fun c d ↦ ∫ t, row r t c*conj (row r t d) ∂ν r) =
      openRightAffineRowMoment v z i r := by
    ext c d
    change (∫ t, row r t c*conj (row r t d) ∂ν r)=_
    unfold row openRightAffineRow openRightAffineRowMoment
    rw [integral_gaussianRowAffine_mul_conj]
    simp [σ,entryVariance,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,
      Complex.real_smul]
  apply congrArg ENNReal.ofReal
  exact congrArg Complex.re (by simpa only [hm] using hr)

end NHBandPoisson
