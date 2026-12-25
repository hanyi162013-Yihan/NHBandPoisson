module

public import NHBandPoisson.OpenKernelNormalizedRows

/-! Exact normalized cofactor moments after the change to path bonds
and deletion of the deterministic anchor. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def kernelNormalizedRowSecondMoment (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) : BandMatrix W (n+1) :=
  Matrix.of fun c e ↦
    match openPathColumnSource a μ r c, openPathColumnSource a μ r e with
    | some (j,s), some (l,t) => (s : ℂ) * (t : ℂ) *
        kernelCofactorRowSecondMoment z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r j l
    | _, _ => 0

noncomputable def openKernelGaussianRows (r : Site W (n+1)) : Measure (OpenKernelActive r → ℂ) :=
  Measure.pi fun _ : OpenKernelActive r ↦ circularGaussian (6 * (W : ℝ≥0))⁻¹

theorem integrable_kernelNormalizedAffineRow (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r c e : Site W (n+1)) :
    Integrable (fun y ↦ kernelNormalizedAffineRow a d z μ r y c *
      conj (kernelNormalizedAffineRow a d z μ r y e)) (openKernelGaussianRows r) := by
  let row := kernelCofactorAffineRow z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r
  have ha (j l : Site W (n+1)) : Integrable (fun y ↦ row y j * conj (row y l)) (openKernelGaussianRows r) :=
    integrable_gaussianRowAffine_mul_conj (6 * (W : ℝ≥0))⁻¹ _ _ _ _
  unfold kernelNormalizedAffineRow openPathSelectColumn
  change Integrable (fun y ↦ (match openPathColumnSource a μ r c with
      | none => 0 | some (j,s) => (s : ℂ) * row y j) *
    conj (match openPathColumnSource a μ r e with
      | none => 0 | some (l,t) => (t : ℂ) * row y l)) _
  cases hc : openPathColumnSource a μ r c with
  | none => simp
  | some p =>
    rcases p with ⟨j,s⟩
    cases he : openPathColumnSource a μ r e with
    | none => simp
    | some q =>
      rcases q with ⟨l,t⟩
      simp only [map_mul,Complex.conj_ofReal]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using (ha j l).const_mul ((s : ℂ) * (t : ℂ))

theorem integral_kernelNormalizedAffineRow (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r c e : Site W (n+1)) :
    (∫ y, kernelNormalizedAffineRow a d z μ r y c *
      conj (kernelNormalizedAffineRow a d z μ r y e) ∂openKernelGaussianRows r) =
      kernelNormalizedRowSecondMoment a d z μ r c e := by
  let row := kernelCofactorAffineRow z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r
  have ha (j l : Site W (n+1)) : (∫ y, row y j * conj (row y l) ∂openKernelGaussianRows r) =
      kernelCofactorRowSecondMoment z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r j l := by
    unfold row kernelCofactorAffineRow openKernelGaussianRows kernelCofactorRowSecondMoment
    rw [integral_gaussianRowAffine_mul_conj]
    simp
  unfold kernelNormalizedAffineRow openPathSelectColumn kernelNormalizedRowSecondMoment
  simp only [Matrix.of_apply]
  cases hc : openPathColumnSource a μ r c with
  | none => simp
  | some p =>
    rcases p with ⟨j,s⟩
    cases he : openPathColumnSource a μ r e with
    | none => simp
    | some q =>
      rcases q with ⟨l,t⟩
      simp only [map_mul,Complex.conj_ofReal]
      change (∫ y, ((s : ℂ) * row y j) * ((t : ℂ) * conj (row y l)) ∂openKernelGaussianRows r) = _
      simp_rw [show ∀ (x y : ℂ), ((s : ℂ)*x)*((t : ℂ)*y) = ((s : ℂ)*(t : ℂ))*(x*y) by
        intro x y; ring]
      rw [integral_const_mul,ha]

theorem kernelNormalizedRowSecondMoment_anchor (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) :
    kernelNormalizedRowSecondMoment a d z μ (Fin.last n,d) = coordinateMoment (Fin.last n,a) 1 := by
  have h (y : OpenKernelActive ((Fin.last n,d) : Site W (n+1)) → ℂ) :
      kernelNormalizedAffineRow a d z μ (Fin.last n,d) y = Pi.single (Fin.last n,a) 1 := by
    funext c
    unfold kernelNormalizedAffineRow
    have he : kernelCofactorAffineRow z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) (Fin.last n,d) y =
        Pi.single (Fin.last n,a) 1 := by
      funext k
      simp [kernelCofactorAffineRow,kernelCofactorRowCoeff,kernelCofactorRowMean,gaussianRowAction]
    rw [he,openPathSelectColumn_anchorVector]
  ext c e
  rw [← integral_kernelNormalizedAffineRow]
  simp_rw [h]
  by_cases hc : c=(Fin.last n,a) <;> by_cases he : e=(Fin.last n,a) <;>
    simp [hc,he,coordinateMoment,openKernelGaussianRows]

noncomputable def kernelNormalizedRetainedMoments (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r : DeletedSite ((Fin.last n,a) : Site W (n+1))) :
    Matrix (DeletedSite ((Fin.last n,a) : Site W (n+1))) (DeletedSite ((Fin.last n,a) : Site W (n+1))) ℂ :=
  (kernelNormalizedRowSecondMoment a d z μ (Equiv.swap (Fin.last n,a) (Fin.last n,d) r.val)).submatrix
    Subtype.val Subtype.val

theorem determinantMoment_kernelNormalizedRetained (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) :
    determinantMoment (kernelNormalizedRowSecondMoment a d z μ) =
      determinantMoment (kernelNormalizedRetainedMoments a d z μ) :=
  determinantMoment_delete_anchor _ _ _ (kernelNormalizedRowSecondMoment_anchor a d z μ)

/-- The actual normalized cofactor expectation is the mixed determinant
of the retained normalized row moments. -/
theorem lintegral_openKernel_normalizedCofactor_eq_determinantMoment (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) :
    let R (A : BandMatrix W (n+1)) : BandMatrix W (n+1) :=
      openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z) *
        openPathAmplitudeBasis a μ * openKernelStandardize a
    (∫⁻ A, ENNReal.ofReal (‖kernelAnchoredRowCofactor (R A) (Fin.last n,a) d‖^2)
      ∂openMatrixLaw W (n+1)) =
      ENNReal.ofReal (determinantMoment (kernelNormalizedRetainedMoments a d z μ)).re := by
  let R (A : BandMatrix W (n+1)) : BandMatrix W (n+1) :=
    openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z) *
      openPathAmplitudeBasis a μ * openKernelStandardize a
  let i : Site W (n+1) := (Fin.last n,a)
  let j : Site W (n+1) := (Fin.last n,d)
  let ν (r : Site W (n+1)) := openKernelGaussianRows r
  let : ∀ r, SigmaFinite (ν r) := fun r ↦ by
    unfold ν openKernelGaussianRows
    infer_instance
  let row := kernelNormalizedAffineRow a d z μ
  let F (A : BandMatrix W (n+1)) := ENNReal.ofReal (‖(R A).adjugate i j‖^2)
  have hR : Continuous R := (((continuous_openKernelFullResidual _).comp
    (continuous_shiftedBandMatrix z)).mul continuous_const).mul continuous_const
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_adjugate_apply i j).comp hR).norm.pow 2).measurable
  have hI (r c e : Site W (n+1)) : Integrable (fun y ↦ row r y c * conj (row r y e)) (ν r) :=
    integrable_kernelNormalizedAffineRow a d z μ r c e
  have hstep (y : OpenKernelRows W (n+1)) : F (assembleOpenKernelRowsFull y) =
      ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2) := by
    unfold F
    rw [Matrix.adjugate_apply]
    exact congrArg (fun B : BandMatrix W (n+1) ↦ ENNReal.ofReal (‖B.det‖^2))
      (normalizedOpenCofactor_eq_affineRows a d z μ hμ y)
  change (∫⁻ A, F A ∂openMatrixLaw W (n+1)) = _
  rw [openMatrixLaw_map_rowsFull,lintegral_map hF continuous_assembleOpenKernelRowsFull.measurable]
  simp_rw [hstep]
  unfold openKernelRowsLaw
  simp_rw [entryLaw_eq_circularGaussian]
  change (∫⁻ y : OpenKernelRows W (n+1), ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2)
    ∂Measure.pi ν) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_det_sq_of_integrable_rowMoments ν row hI)
    (ae_of_all _ (fun _ ↦ sq_nonneg _))]
  have hr := integral_norm_det_sq_eq_determinantMoment ν row hI
  rw [integral_complex_ofReal] at hr
  have hm (r : Site W (n+1)) : Matrix.of (fun c e ↦ ∫ t, row r t c * conj (row r t e) ∂ν r) =
      kernelNormalizedRowSecondMoment a d z μ r := by
    ext c e
    exact integral_kernelNormalizedAffineRow a d z μ r c e
  rw [← determinantMoment_kernelNormalizedRetained]
  apply congrArg ENNReal.ofReal
  exact congrArg Complex.re (by simpa only [hm] using hr)

end NHBandPoisson
