module

public import NHBandPoisson.OpenGapGaussianSplit

/-! Apply diagonal averaging to the Schur complement of the actual
open Gaussian ensemble. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n ℓ : ℕ}

theorem openPathSupportedMatrix_shift (A : BandMatrix W ℓ) (hA : openPathSupportedMatrix A) (z : ℂ) :
    openPathSupportedMatrix (shiftedBandMatrix A z) := by
  intro i j h
  have hij : i≠j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
  simp [shiftedBandMatrix,hij,hA i j h]

theorem openPathSupportedMatrix_assembleOpen (x : OpenDirectedEntry W ℓ → ℂ) :
    openPathSupportedMatrix (assembleOpen x) := by
  intro i j h
  simp only [assembleOpen,dite_eq_right h]

theorem submatrix_shiftedBandMatrix {I : Type*} [DecidableEq I]
    (A : BandMatrix W ℓ) (z : ℂ) (e : I ↪ Site W ℓ) :
    (shiftedBandMatrix A z).submatrix e e=A.submatrix e e-z • 1 := by
  ext i j
  simp [shiftedBandMatrix,Matrix.one_apply,e.injective.eq_iff]

theorem ae_openMatrixLaw_supported (W ℓ : ℕ) : ∀ᵐ A ∂openMatrixLaw W ℓ, openPathSupportedMatrix A := by
  rw [openMatrixLaw,(measurableEmbedding_assembleOpen W ℓ).ae_map_iff]
  exact Filter.Eventually.of_forall openPathSupportedMatrix_assembleOpen

theorem ae_openGapShifted_det_ne_zero (g : Fin (n+1) → ℕ) (hW : 0<W) (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw W (openGapCells g), (shiftedBandMatrix A z).det≠0 ∧
      ∀ b, (openGapInternalMatrix g (shiftedBandMatrix A z) b).det≠0 := by
  have hA : ∀ᵐ A ∂openMatrixLaw W (openGapCells g), (shiftedBandMatrix A z).det≠0 := by
    filter_upwards [ae_open_det_shift_submatrix_ne_zero hW
      (Function.Embedding.refl (Site W (openGapCells g))) z] with A hA
    change (shiftedBandMatrix A z).det≠0 at hA
    exact hA
  have hD : ∀ᵐ A ∂openMatrixLaw W (openGapCells g),
      ∀ b, (openGapInternalMatrix g (shiftedBandMatrix A z) b).det≠0 := by
    rw [ae_all_iff]
    intro b
    let e : Site W (g b) ↪ Site W (openGapCells g) :=
      ⟨openGapInternalSite g b,fun i j h ↦ by
        have he := (openGapSiteEquiv W g).injective (show
          openGapSiteEquiv W g (Sum.inr ⟨b,i⟩)=openGapSiteEquiv W g (Sum.inr ⟨b,j⟩) from h)
        exact (Sigma.mk.inj (Sum.inr.inj he)).2.eq⟩
    simpa only [openGapInternalMatrix,show openGapInternalSite (W := W) g b=⇑e from rfl,
      submatrix_shiftedBandMatrix] using ae_open_det_shift_submatrix_ne_zero hW e z
  exact hA.and hD

theorem measurable_openGapCompressed (W : ℕ) (g : Fin (n+1) → ℕ) :
    Measurable (openGapCompressed (W := W) g) := by
  have hB (b) : Measurable (fun A : BandMatrix W (openGapCells g) ↦ openGapEntering g A b) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hC (b) : Measurable (fun A : BandMatrix W (openGapCells g) ↦ openGapLeaving g A b) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hD (b) : Measurable (fun A : BandMatrix W (openGapCells g) ↦ (openGapInternalMatrix g A b)⁻¹) :=
    measurable_complexMatrixInverse.comp (continuous_id.matrix_submatrix _ _).measurable
  have hA : Measurable (fun A : BandMatrix W (openGapCells g) ↦
      A.submatrix (openGapKeptSite g) (openGapKeptSite g)) :=
    (continuous_id.matrix_submatrix _ _).measurable
  apply Measurable.of_eval_matrix
  intro i j
  simp only [openGapCompressed,Matrix.sub_apply,Matrix.sum_apply]
  refine (hA.eval_matrix (i := i) (j := j)).sub (Finset.measurable_fun_sum _ fun b _ ↦ ?_)
  exact (measurable_matrixMul_complex (measurable_matrixMul_complex (hB b) (hD b)) (hC b)).eval_matrix

noncomputable def squareMassPower {I J : Type*} [Fintype I] [Fintype J] (p : ℝ) (B : Matrix I J ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((matrixSquareMass B)^p)

theorem measurable_squareMassPower {I J : Type*} [Fintype I] [Fintype J] (p : ℝ) :
    Measurable (squareMassPower (I := I) (J := J) p) :=
  ENNReal.measurable_ofReal.comp ((measurable_realRpow_const p).comp measurable_matrixSquareMass)

noncomputable def openGapBondProduct (g : Fin (n+1) → ℕ) (p : ℝ) (A : BandMatrix W (openGapCells g)) : ℝ≥0∞ :=
  ∏ e : Fin n, squareMassPower p (openForwardBlock (openGapCompressed g A) e)

theorem measurable_openGapBondProduct (W : ℕ) (g : Fin (n+1) → ℕ) (p : ℝ) :
    Measurable (openGapBondProduct (W := W) g p) :=
  Finset.measurable_fun_prod _ fun _e _ ↦
    (measurable_squareMassPower p).comp
      ((continuous_id.matrix_submatrix _ _).measurable.comp (measurable_openGapCompressed W g))

theorem openGapBondProduct_addKeptDiagonal (g : Fin (n+1) → ℕ) (p : ℝ) (A : BandMatrix W (openGapCells g))
    (Y : Fin (n+1) → BandMatrix W 1) :
    openGapBondProduct g p (A+liftOpenGapKeptDiagonal g Y)=openGapBondProduct g p A := by
  rw [openGapBondProduct,openGapBondProduct,openGapCompressed_addKeptDiagonal]
  exact Finset.prod_congr rfl fun e _ ↦ congrArg (squareMassPower p) (openForwardBlock_addDiagonal _ Y e)

theorem shiftedBandMatrix_add (A B : BandMatrix W ℓ) (z : ℂ) :
    shiftedBandMatrix (A+B) z=shiftedBandMatrix A z+B := by
  unfold shiftedBandMatrix
  abel

theorem extractBlock_submatrix_openGapKept (g : Fin (n+1) → ℕ)
    (A : BandMatrix W (openGapCells g)) (i j : Fin (n+1)) :
    extractBlock (A.submatrix (openGapKeptSite g) (openGapKeptSite g)) i j =
      extractBlock A (openGapKept g i) (openGapKept g j) := rfl

set_option maxHeartbeats 400000 in
/-- After integrating the independent retained diagonal blocks, only the
product of forward couplings in the eliminated chain remains. -/
theorem lintegral_openGapKeptCorner_le_bondProduct_of_bound (g : Fin (n+1) → ℕ) (hW : 0<W)
    (z : ℂ) {p : ℝ} (hp : 0<p) (K : ℝ≥0∞)
    (hDense : ∀ M : Matrix (Fin W) (Fin W) ℂ,
      (∫⁻ Y, ENNReal.ofReal ((matrixSquareMass (M+extractBlock Y 0 0)⁻¹)^p) ∂denseBoxLaw W W 1)≤K) :
    (∫⁻ A, squareMassPower p
        (extractBlock (shiftedBandMatrix A z)⁻¹ (openGapKept g 0) (openGapKept g (Fin.last n)))
      ∂openMatrixLaw W (openGapCells g)) ≤
    K^(n+1) *
      ∫⁻ A, openGapBondProduct g p (shiftedBandMatrix A z) ∂openMatrixLaw W (openGapCells g) := by
  let E := openGapKeptEntryEmbedding W g
  let S := entrySplitEmbedding (X := ℂ) E
  let α := GaussianDiagonalEntry W (n+1) → ℂ
  let β := OpenGapExteriorEntry W g → ℂ
  let := entryEmbeddingExteriorFintype E
  let μ : Measure α := Measure.pi (fun _ ↦ entryLaw W)
  let ν : Measure β := Measure.pi (fun _ ↦ entryLaw W)
  let P := openMatrixLaw W (openGapCells g)
  let B := K^(n+1)
  let T (A : BandMatrix W (openGapCells g)) := shiftedBandMatrix A z
  let Q (x : β) := shiftedBandMatrix (openGapExteriorMatrix g x) z
  let L (A : BandMatrix W (openGapCells g)) :=
    squareMassPower p (extractBlock (T A)⁻¹ (openGapKept g 0) (openGapKept g (Fin.last n)))
  let F (A : BandMatrix W (openGapCells g)) :=
    squareMassPower p (extractBlock (openGapCompressed g (T A))⁻¹ 0 (Fin.last n))
  let C (A : BandMatrix W (openGapCells g)) := openGapBondProduct g p (T A)
  have hF : Measurable F := (measurable_squareMassPower p).comp
    ((continuous_id.matrix_submatrix _ _).measurable.comp
      (measurable_complexMatrixInverse.comp
        ((measurable_openGapCompressed W g).comp (continuous_shiftedBandMatrix z).measurable)))
  have hC : Measurable C :=
    (measurable_openGapBondProduct W g p).comp (continuous_shiftedBandMatrix z).measurable
  have hLF : L=ᵐ[P] F := by
    filter_upwards [ae_openMatrixLaw_supported W (openGapCells g),ae_openGapShifted_det_ne_zero g hW z] with A hA hD
    have h := submatrix_inv_eq_openGapCompressed g (T A) (openPathSupportedMatrix_shift A hA z) hD.1 hD.2
    have hK := congrArg (fun M : BandMatrix W (n+1) ↦ extractBlock M 0 (Fin.last n)) h
    rw [extractBlock_submatrix_openGapKept] at hK
    unfold L F
    rw [hK]
  have hS : MeasurePreserving S (openSampleLaw W (openGapCells g)) (μ.prod ν) :=
    measurePreserving_entrySplitEmbedding E (entryLaw W)
  have hMap : MeasurePreserving (assembleOpen ∘ S.symm) (μ.prod ν) P :=
    (show MeasurePreserving assembleOpen (openSampleLaw W (openGapCells g)) P from
      ⟨(continuous_assembleOpen W (openGapCells g)).measurable,rfl⟩).comp (hS.symm S)
  let R : α × β → BandMatrix W (openGapCells g) := assembleOpen ∘ S.symm
  have hR (d : α) (x : β) :
      T (R (d,x))=Q x+liftOpenGapKeptDiagonal g (assembleGaussianDiagonal d) := by
    change shiftedBandMatrix (assembleOpen (S.symm (d,x))) z=_
    rw [show assembleOpen (S.symm (d,x)) =
      openGapExteriorMatrix g x+liftOpenGapKeptDiagonal g (assembleGaussianDiagonal d) from
      assembleOpen_entrySplitKept_symm g d x,shiftedBandMatrix_add]
  have hAvg (x : β) : (∫⁻ d, F (R (d,x)) ∂μ) ≤ B*openGapBondProduct g p (Q x) := by
    let M := openGapCompressed g (Q x)
    let H (Y : Fin (n+1) → BandMatrix W 1) :=
      squareMassPower p (extractBlock (openAddDiagonal M Y)⁻¹ 0 (Fin.last n))
    have hH : Measurable H := (measurable_squareMassPower p).comp
      ((continuous_id.matrix_submatrix _ _).measurable.comp
        (measurable_complexMatrixInverse.comp (measurable_openAddDiagonal M)))
    have he (d : α) : F (R (d,x))=H (assembleGaussianDiagonal d) := by
      unfold F H M
      rw [hR,openGapCompressed_addKeptDiagonal]
    have hSupp := openPathSupportedMatrix_gapCompressed g (Q x)
      (openPathSupportedMatrix_shift _ (openPathSupportedMatrix_openGapExterior g x) z)
    calc
      _ = ∫⁻ d, H (assembleGaussianDiagonal d) ∂μ := lintegral_congr he
      _ = ∫⁻ Y, H Y ∂Measure.pi (fun _ : Fin (n+1) ↦ denseBoxLaw W W 1) :=
        (measurePreserving_assembleGaussianDiagonal W W (n+1)).lintegral_comp hH
      _ ≤ _ := lintegral_openDiagonalSchurMoment_le_of_bound hW M hSupp hp K hDense
  have hCV (d : α) (x : β) : C (R (d,x))=openGapBondProduct g p (Q x) := by
    unfold C
    rw [hR,openGapBondProduct_addKeptDiagonal]
  have hI : (∫⁻ A, C A ∂P) = ∫⁻ x, openGapBondProduct g p (Q x) ∂ν := by
    calc
      _ = ∫⁻ q, C (R q) ∂μ.prod ν := (hMap.lintegral_comp hC).symm
      _ = ∫⁻ x, ∫⁻ d, C (R (d,x)) ∂μ ∂ν :=
        lintegral_prod_symm' _ (hC.comp hMap.measurable)
      _ = _ := lintegral_congr fun x ↦ by simp_rw [hCV,lintegral_const,measure_univ,mul_one]
  change (∫⁻ A, L A ∂P) ≤ B*(∫⁻ A, C A ∂P)
  rw [lintegral_congr_ae hLF,hI]
  calc
    _ = ∫⁻ q, F (R q) ∂μ.prod ν := (hMap.lintegral_comp hF).symm
    _ = ∫⁻ x, ∫⁻ d, F (R (d,x)) ∂μ ∂ν :=
      lintegral_prod_symm' _ (hF.comp hMap.measurable)
    _ ≤ ∫⁻ x, B*openGapBondProduct g p (Q x) ∂ν := lintegral_mono hAvg
    _ = _ := lintegral_const_mul _ ((measurable_openGapBondProduct W g p).comp
      ((continuous_shiftedBandMatrix z).comp (continuous_openGapExteriorMatrix W g)).measurable)

theorem lintegral_openGapKeptCorner_le_bondProduct (g : Fin (n+1) → ℕ) (hW : 0<W)
    (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ A, squareMassPower p
        (extractBlock (shiftedBandMatrix A z)⁻¹ (openGapKept g 0) (openGapKept g (Fin.last n)))
      ∂openMatrixLaw W (openGapCells g)) ≤
    (gaussianDiagonalInverseBound W W p)^(n+1) *
      ∫⁻ A, openGapBondProduct g p (shiftedBandMatrix A z) ∂openMatrixLaw W (openGapCells g) :=
  lintegral_openGapKeptCorner_le_bondProduct_of_bound g hW z hp _
    (fun M ↦ lintegral_denseDiagonalInverseBlock_le hW M hp hp')

end NHBandPoisson
