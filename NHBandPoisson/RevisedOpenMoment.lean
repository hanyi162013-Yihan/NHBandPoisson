module

public import NHBandPoisson.RevisedOpenAffine

/-! The normalized open spectral insertion is the determinant moment
of the independent affine rows, including the mixed column. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def physicalResidual (a : Fin W) (μ : Fin (n+1) → ℝ) (z : ℂ) (A : BandMatrix W (n+1)) :=
  openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z)

theorem physicalResidual_ae (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b) :
    ∀ᵐ A ∂openMatrixLaw W (n+1), physicalResidual a μ z A *ᵥ alignedVector a μ=0 :=
  ae_openKernelFullResidual_mulVec_eq_zero z _ (fun b ↦ by
    rw [blockMass_alignedVector a μ b (hμ b).le]
    exact hμ b)

theorem continuous_normalizedResidual (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) :
    Continuous (fun A ↦ normalized a μ (physicalResidual a μ z A)) :=
  (((continuous_openKernelFullResidual _).comp (continuous_shiftedBandMatrix z)).mul
    continuous_const).mul continuous_const

theorem inserted_moment (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (u : BandVector W (n+1)) :
    (∫⁻ A, ENNReal.ofReal
      (‖((normalized a μ (physicalResidual a μ z A)).updateCol (Fin.last n,a) u).det‖^2)
        ∂openMatrixLaw W (n+1)) =
      ENNReal.ofReal (determinantMoment (insertedMoment a z μ u)).re := by
  let R (A : BandMatrix W (n+1)) := normalized a μ (physicalResidual a μ z A)
  let i := (Fin.last n,a)
  let ν (r : Site W (n+1)) := openKernelGaussianRows r
  let : ∀ r, SigmaFinite (ν r) := fun r ↦ by
    unfold ν openKernelGaussianRows
    infer_instance
  let row := insertedRow a z μ u
  let F (A : BandMatrix W (n+1)) := ENNReal.ofReal (‖((R A).updateCol i u).det‖^2)
  have hR : Continuous R := continuous_normalizedResidual a z μ
  have hU : Continuous (fun A ↦ (R A).updateCol i u) := by
    apply continuous_matrix
    intro r c
    by_cases hc : c=i
    · subst c
      simp only [Matrix.updateCol_self]
      exact continuous_const
    · simp only [Matrix.updateCol_ne hc]
      exact hR.matrix_elem _ _
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hU.matrix_det.norm.pow 2).measurable
  have hI (r c e : Site W (n+1)) : Integrable (fun y ↦ row r y c * conj (row r y e)) (ν r) :=
    (insertedRow_integral hn a z μ u r c e).1
  have hstep (y : OpenKernelRows W (n+1)) : F (assembleOpenKernelRowsFull y) =
      ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2) := by
    apply congrArg (fun B : BandMatrix W (n+1) ↦ ENNReal.ofReal (‖B.det‖^2))
    unfold R physicalResidual
    rw [normalized_rows hn a z hμ]
    ext r c
    by_cases hc : c=i <;> simp [row,insertedRow,← show i=(Fin.last n,a) from rfl,hc]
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
      insertedMoment a z μ u r := by
    ext c e
    exact (insertedRow_integral hn a z μ u r c e).2
  apply congrArg ENNReal.ofReal
  exact congrArg Complex.re (by simpa only [hm] using hr)

def spectralMoment (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (I : Finset (Fin (n+1))) :=
  insertedMoment a z μ (traceColumn a μ I)

theorem normalized_spectral_moment (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (I : Finset (Fin (n+1))) :
    ENNReal.ofReal (normalization W μ)*residualMean (traceNumerator I) z (alignedVector a μ)=
      ENNReal.ofReal (determinantMoment (spectralMoment a z μ I)).re := by
  rw [spectralMoment,← inserted_moment hn a z hμ,residualMean,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [physicalResidual_ae a z hμ] with A hA
  rw [normalized_trace a I hμ _ hA,ENNReal.ofReal_mul (normalization_pos (Fin.pos a) hμ).le]
  rfl

end NHBandPoisson.RevisedOpen
