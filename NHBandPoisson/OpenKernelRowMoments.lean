module

public import NHBandPoisson.OpenKernelAlignedEnergy
public import NHBandPoisson.RegressionMoments
public import NHBandPoisson.DeterminantMoment

/-! Exact independent row moments for the signed kernel cofactors. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenKernelRows (W ℓ : ℕ) := ∀ r : Site W ℓ, OpenKernelActive r → ℂ

def openKernelAllRowIndexEquiv (W ℓ : ℕ) :
    (Σ r : Site W ℓ, OpenKernelActive r) ≃ OpenDirectedEntry W ℓ where
  toFun p := ⟨(p.1,p.2.val),p.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def openKernelRowsLaw (W ℓ : ℕ) : Measure (OpenKernelRows W ℓ) :=
  Measure.pi fun r ↦ Measure.pi fun _ : OpenKernelActive r ↦ entryLaw W

noncomputable def splitOpenKernelRowsFull (W ℓ : ℕ) :
    (OpenDirectedEntry W ℓ → ℂ) ≃ᵐ OpenKernelRows W ℓ :=
  (MeasurableEquiv.piCongrLeft (fun _ : Σ r : Site W ℓ, OpenKernelActive r ↦ ℂ)
    (openKernelAllRowIndexEquiv W ℓ).symm).trans
      (MeasurableEquiv.piCurry (fun (r : Site W ℓ) (_ : OpenKernelActive r) ↦ ℂ))

theorem measurePreserving_splitOpenKernelRowsFull (W ℓ : ℕ) :
    MeasurePreserving (splitOpenKernelRowsFull W ℓ) (openSampleLaw W ℓ) (openKernelRowsLaw W ℓ) :=
  (measurePreserving_piCurry (fun (_ : Site W ℓ) _ ↦ entryLaw W)).comp
    (measurePreserving_piCongrLeft (fun _ : Σ r : Site W ℓ, OpenKernelActive r ↦ entryLaw W)
      (openKernelAllRowIndexEquiv W ℓ).symm)

def assembleOpenKernelRowsFull (y : OpenKernelRows W ℓ) : BandMatrix W ℓ :=
  fun r j ↦ if h : OpenAdjacent r.1 j.1 then y r ⟨j,h⟩ else 0

theorem continuous_assembleOpenKernelRowsFull :
    Continuous (assembleOpenKernelRowsFull (W := W) (ℓ := ℓ)) := by
  apply continuous_matrix
  intro r j
  unfold assembleOpenKernelRowsFull
  split
  · rename_i h
    exact (continuous_apply (⟨j,h⟩ : OpenKernelActive r)).comp (continuous_apply r)
  · exact continuous_const

theorem openMatrixLaw_map_rowsFull :
    openMatrixLaw W ℓ = (openKernelRowsLaw W ℓ).map assembleOpenKernelRowsFull := by
  rw [← (measurePreserving_splitOpenKernelRowsFull W ℓ).map_eq,
    Measure.map_map continuous_assembleOpenKernelRowsFull.measurable (splitOpenKernelRowsFull W ℓ).measurable]
  have he : assembleOpenKernelRowsFull ∘ splitOpenKernelRowsFull W ℓ = assembleOpen := by
    funext y r j
    change assembleOpenKernelRowsFull (splitOpenKernelRowsFull W ℓ y) r j = assembleOpen y r j
    unfold assembleOpenKernelRowsFull assembleOpen
    by_cases h : OpenAdjacent r.1 j.1
    · rw [dite_eq_left h,dite_eq_left h]
      exact piCongrLeft_complex_apply (openKernelAllRowIndexEquiv W ℓ) y ⟨r,⟨j,h⟩⟩
    · rw [dite_eq_right h,dite_eq_right h]
  rw [he]
  rfl

/-- Coefficients of a centered retained entry in the cofactor matrix.
The replaced output row carries only its deterministic anchor entry. -/
noncomputable def kernelCofactorRowCoeff (v : BandVector W ℓ) (dropped r c : Site W ℓ)
    (j : OpenKernelActive r) : ℂ :=
  if r=dropped then 0 else if h : OpenAdjacent r.1 c.1 then
    gaussianResidualCoefficients (fun k : OpenKernelActive r ↦ v k.val) ⟨c,h⟩ j else 0

noncomputable def kernelCofactorRowMean (z : ℂ) (v : BandVector W ℓ)
    (pin dropped r c : Site W ℓ) : ℂ :=
  if r=dropped then (Pi.single pin (1 : ℂ) : BandVector W ℓ) c else
    (if h : OpenAdjacent r.1 c.1 then
      gaussianRowLift (fun k : OpenKernelActive r ↦ v k.val) (z*v r) ⟨c,h⟩ else 0) -
    (if r=c then z else 0)

noncomputable def kernelCofactorAffineRow (z : ℂ) (v : BandVector W ℓ)
    (pin dropped r : Site W ℓ) (y : OpenKernelActive r → ℂ) (c : Site W ℓ) : ℂ :=
  gaussianRowAction (kernelCofactorRowCoeff v dropped r c) y + kernelCofactorRowMean z v pin dropped r c

theorem openKernelFullResidual_updateRow_eq_affine (z : ℂ) (v : BandVector W ℓ)
    (pin dropped : Site W ℓ) (y : OpenKernelRows W ℓ) :
    (openKernelFullResidual v (shiftedBandMatrix (assembleOpenKernelRowsFull y) z)).updateRow dropped
      (Pi.single pin 1) = Matrix.of (fun r ↦ kernelCofactorAffineRow z v pin dropped r (y r)) := by
  ext r c
  by_cases hr : r=dropped
  · subst r
    simp [kernelCofactorAffineRow,kernelCofactorRowCoeff,kernelCofactorRowMean,gaussianRowAction]
  · rw [Matrix.updateRow_ne hr]
    by_cases hc : OpenAdjacent r.1 c.1
    · let p : OpenKernelActive r := ⟨c,hc⟩
      let vR (j : OpenKernelActive r) := v j.val
      let D (j : OpenKernelActive r) := (z • (1 : BandMatrix W ℓ)) r j.val
      have he : (fun j : OpenKernelActive r ↦
          shiftedBandMatrix (assembleOpenKernelRowsFull y) z r j.val) = y r-D := by
        funext j
        simp [D,shiftedBandMatrix,assembleOpenKernelRowsFull,j.property]
      change openKernelFullResidual v (shiftedBandMatrix (assembleOpenKernelRowsFull y) z) r p.val = _
      rw [openKernelFullResidual_active,he,gaussianRowResidual_sub_eq_regressed_sub,
        show gaussianRowAction vR D = z*v r from gaussianRowAction_openDiagonal v z r]
      change _ = kernelCofactorAffineRow z v pin dropped r (y r) c
      have hCoeff : kernelCofactorRowCoeff v dropped r c = gaussianResidualCoefficients vR p := by
        funext j
        simp [kernelCofactorRowCoeff,hr,hc,vR,p]
      simp only [gaussianRowAtAction, Pi.sub_apply,Pi.add_apply,gaussianRowResidual_eq_action,
        kernelCofactorAffineRow,hCoeff,kernelCofactorRowMean,hr,ite_false,dite_eq_left hc]
      have hd : D p = if r=c then z else 0 := by
        unfold D p
        by_cases hj : r=c <;> simp [hj]
      rw [hd]
      ring
    · have hne : r ≠ c := fun e ↦ hc (Or.inl (congrArg Prod.fst e))
      have hz : shiftedBandMatrix (assembleOpenKernelRowsFull y) z r c = 0 := by
        simp [shiftedBandMatrix,assembleOpenKernelRowsFull,hc,hne]
      rw [openKernelFullResidual_off_support _ _ hz hc]
      simp [kernelCofactorAffineRow,kernelCofactorRowCoeff,kernelCofactorRowMean,hr,hc,hne,gaussianRowAction]

noncomputable def kernelCofactorRowSecondMoment (z : ℂ) (v : BandVector W ℓ)
    (pin dropped r : Site W ℓ) : BandMatrix W ℓ :=
  Matrix.of fun c d ↦ (2 * ((((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : ℂ)) *
      (∑ j : OpenKernelActive r, kernelCofactorRowCoeff v dropped r c j *
        conj (kernelCofactorRowCoeff v dropped r d j)) +
    kernelCofactorRowMean z v pin dropped r c * conj (kernelCofactorRowMean z v pin dropped r d)

/-- Each signed kernel cofactor has a finite squared moment given by
the mixed determinant of its independent row second moments. -/
theorem lintegral_openKernel_anchoredCofactor_eq_determinantMoment (z : ℂ) (v : BandVector W ℓ)
    (pin dropped : Site W ℓ) :
    (∫⁻ A, ENNReal.ofReal (‖(openKernelFullResidual v (shiftedBandMatrix A z)).adjugate pin dropped‖^2)
      ∂openMatrixLaw W ℓ) =
      ENNReal.ofReal (determinantMoment (kernelCofactorRowSecondMoment z v pin dropped)).re := by
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  let ν := fun r : Site W ℓ ↦ Measure.pi (fun _ : OpenKernelActive r ↦ circularGaussian σ)
  let row := kernelCofactorAffineRow z v pin dropped
  let F (A : BandMatrix W ℓ) := ENNReal.ofReal
    (‖(openKernelFullResidual v (shiftedBandMatrix A z)).adjugate pin dropped‖^2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_adjugate_apply pin dropped).comp ((continuous_openKernelFullResidual _).comp
      (continuous_shiftedBandMatrix z))).norm.pow 2).measurable
  have hI (r c d : Site W ℓ) :
      Integrable (fun y ↦ row r y c * conj (row r y d)) (ν r) :=
    integrable_gaussianRowAffine_mul_conj σ _ _ _ _
  have hstep (y : OpenKernelRows W ℓ) : F (assembleOpenKernelRowsFull y) =
      ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2) := by
    unfold F
    rw [Matrix.adjugate_apply,openKernelFullResidual_updateRow_eq_affine]
  change (∫⁻ A, F A ∂openMatrixLaw W ℓ) = _
  rw [openMatrixLaw_map_rowsFull,lintegral_map hF continuous_assembleOpenKernelRowsFull.measurable]
  simp_rw [hstep]
  unfold openKernelRowsLaw
  simp_rw [entryLaw_eq_circularGaussian]
  change (∫⁻ y : OpenKernelRows W ℓ, ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2)
    ∂Measure.pi ν) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_det_sq_of_integrable_rowMoments ν row hI)
    (ae_of_all _ (fun _ ↦ sq_nonneg _))]
  have hr := integral_norm_det_sq_eq_determinantMoment ν row hI
  rw [integral_complex_ofReal] at hr
  have hm (r : Site W ℓ) : Matrix.of (fun c d ↦ ∫ t, row r t c * conj (row r t d) ∂ν r) =
      kernelCofactorRowSecondMoment z v pin dropped r := by
    ext c d
    change (∫ t, row r t c * conj (row r t d) ∂ν r) = _
    unfold row kernelCofactorAffineRow kernelCofactorRowSecondMoment
    rw [integral_gaussianRowAffine_mul_conj]
    simp [σ]
  apply congrArg ENNReal.ofReal
  exact congrArg Complex.re (by simpa only [hm] using hr)

end NHBandPoisson
