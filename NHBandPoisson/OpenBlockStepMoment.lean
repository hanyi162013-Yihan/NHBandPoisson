module

public import NHBandPoisson.OpenDeletedBlockStep
public import NHBandPoisson.BoxBondExteriorMoment

/-! Averaging a deterministic open-chain Schur step costs the moment of
one fresh diagonal block and one fresh joining bond. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r : ℕ}

noncomputable def boxResolventBlockMoment (μ : Measure (BandMatrix W ℓ)) (a b : Fin ℓ)
    (z : ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ A, squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a b) ∂μ

theorem measurable_boxResolventBlockFactor (W : ℕ) (a b : Fin ℓ) (z : ℂ) (p : ℝ) :
    Measurable (fun A : BandMatrix W ℓ ↦ squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a b)) :=
  (measurable_squareMassPower p).comp ((measurable_extractBlock W a b).comp
    (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable))

noncomputable def openResolventBlockStepCost (W : ℕ) (p : ℝ) : ℝ≥0∞ :=
  gaussianDiagonalInverseBound W W p*ENNReal.ofReal (2*(W : ℝ))

theorem openBoxResolventBlockMoment_diag_le (hW : 0<W) (a : Fin ℓ) (z : ℂ) {p : ℝ}
    (hp : 0<p) (hp' : p<1) :
    boxResolventBlockMoment (openMatrixLaw W ℓ) a a z p≤gaussianDiagonalInverseBound W W p := by
  have h := lintegral_openDiagonalSchurMoment_weighted_le hW a z hp hp'
    (fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl)
  simpa [boxResolventBlockMoment] using h

theorem openBoxResolventBlockMoment_le_of_step (hW : 0<W) (a b c : Fin ℓ)
    (hac : a≠c) (hAdj : OpenAdjacent a c) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1)
    (e : Site W r ↪ Site W ℓ) (he : ∀ j, (e j).1≠a) (j k : Fin r)
    (hM : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W r))
    (hStep : ∀ᵐ A ∂openMatrixLaw W ℓ, extractBlock (shiftedBandMatrix A z)⁻¹ a b =
      -(extractBlock (shiftedBandMatrix A z)⁻¹ a a * extractBlock A a c *
        extractBlock (shiftedBandMatrix (A.submatrix e e) z)⁻¹ j k)) :
    boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p ≤
      openResolventBlockStepCost W p * boxResolventBlockMoment (openMatrixLaw W r) j k z p := by
  let μ := openMatrixLaw W ℓ
  let B (A : BandMatrix W ℓ) := squareMassPower p (extractBlock A a c)
  let F (A : BandMatrix W r) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ j k)
  let J (A : BandMatrix W ℓ) := F (A.submatrix e e)
  let g (A : BandMatrix W ℓ) := B A*J A
  have hB : Measurable B := (measurable_squareMassPower p).comp (measurable_extractBlock W a c)
  have hF : Measurable F := measurable_boxResolventBlockFactor W j k z p
  have hJ : Measurable J := hF.comp hM.measurable
  have hg : Measurable g := hB.mul hJ
  have hSub (A D : BandMatrix W ℓ) (d : Fin ℓ) (h : bondExteriorEq a d A D) : A.submatrix e e=D.submatrix e e := by
    ext i j
    exact h _ _ (Or.inl (he i))
  have hgE (A D : BandMatrix W ℓ) (h : blockExteriorEq a A D) : g A=g D := by
    have hBond : extractBlock A a c=extractBlock D a c := by
      ext i j
      exact h _ _ (Or.inr hac.symm)
    unfold g B J
    rw [hSub A D a h,hBond]
  have hJE (A D : BandMatrix W ℓ) (h : bondExteriorEq a c A D) : J A=J D := by
    unfold J
    rw [hSub A D c h]
  calc
    _ ≤ ∫⁻ A, squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a a)*g A ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hStep] with A hA
      rw [hA,show ∀ M : Matrix (Fin W) (Fin W) ℂ, squareMassPower p (-M)=squareMassPower p M from
        fun M ↦ by unfold squareMassPower; rw [matrixSquareMass_neg],Matrix.mul_assoc]
      exact (squareMassPower_mul_le hp.le _ _).trans
        (mul_le_mul_of_nonneg_left (squareMassPower_mul_le hp.le _ _) zero_le)
    _ ≤ gaussianDiagonalInverseBound W W p*(∫⁻ A, g A ∂μ) :=
      lintegral_openDiagonalSchurMoment_weighted_le hW a z hp hp' g hg hgE
    _ ≤ gaussianDiagonalInverseBound W W p*(ENNReal.ofReal (2*(W : ℝ))*(∫⁻ A, J A ∂μ)) :=
      mul_le_mul_of_nonneg_left (lintegral_openBoxBond_weighted_le hW hAdj hp.le hp'.le J hJ hJE) zero_le
    _ = _ := by
      rw [show (∫⁻ A, J A ∂μ) = boxResolventBlockMoment (openMatrixLaw W r) j k z p from hM.lintegral_comp hF]
      unfold openResolventBlockStepCost
      rw [mul_assoc]

theorem ae_openRight_shifted_det_ne_zero (hW : 0<W) (a : Fin ℓ) (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, (openRightMatrix (shiftedBandMatrix A z) a).det≠0 := by
  filter_upwards [ae_open_det_shift_submatrix_ne_zero hW (openRightSite W a) z] with A hA
  unfold openRightMatrix
  rwa [submatrix_shiftedBandMatrix]

theorem openBoxResolventBlockMoment_right_step (hW : 0<W) (a : Fin ℓ)
    (j : Fin (openRightLength a)) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    let f : Fin (openRightLength a) := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
    boxResolventBlockMoment (openMatrixLaw W ℓ) a (openRightBlock a j) z p ≤
      openResolventBlockStepCost W p * boxResolventBlockMoment (openMatrixLaw W (openRightLength a)) f j z p := by
  intro f
  let c := openRightBlock a f
  let e := openRightSite W a
  have hAdj : OpenAdjacent a c := (openAdjacent_to_right_iff a f).mpr rfl
  have hac : a≠c := (openRightDeletedBlock a f).property.symm
  have he (i : Site W (openRightLength a)) : (e i).1≠a := (openRightDeletedBlock a i.1).property
  have hM : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W (openRightLength a)) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W _ (openRightBound a)⟩
  apply openBoxResolventBlockMoment_le_of_step hW a _ c hac hAdj z hp hp' e he f j hM
  filter_upwards [ae_openMatrixLaw_supported W ℓ,ae_open_deletedBlock_det_ne_zero hW z a,
    ae_openRight_shifted_det_ne_zero hW a z] with A hA hMD hR
  have h := extractBlock_inv_openRight_step (shiftedBandMatrix A z) a j
    (openPathSupportedMatrix_shift A hA z) hMD.1 hMD.2 hR
  change extractBlock (shiftedBandMatrix A z)⁻¹ a (openRightBlock a j) =
    -(extractBlock (shiftedBandMatrix A z)⁻¹ a a*extractBlock (shiftedBandMatrix A z) a c*
      extractBlock (openRightMatrix (shiftedBandMatrix A z) a)⁻¹ f j) at h
  rw [h,extractBlock_shiftedBandMatrix_of_ne A z hac]
  have hE : openRightMatrix (shiftedBandMatrix A z) a=shiftedBandMatrix (A.submatrix e e) z :=
    submatrix_shiftedBandMatrix A z e
  rw [hE]

theorem openBoxResolventBlockMoment_left_step (hW : 0<W) (a : Fin ℓ)
    (j : Fin a.val) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    let f : Fin a.val := ⟨a.val-1,by have := j.isLt; omega⟩
    boxResolventBlockMoment (openMatrixLaw W ℓ) a (openLeftBlock a j) z p ≤
      openResolventBlockStepCost W p * boxResolventBlockMoment (openMatrixLaw W a.val) f j z p := by
  intro f
  let c := openLeftBlock a f
  let e := openLeftSite W a
  have hAdj : OpenAdjacent a c := (openAdjacent_to_left_iff a f).mpr (by change a.val-1+1=a.val; have := j.isLt; omega)
  have hac : a≠c := (openLeftDeletedBlock a f).property.symm
  have he (i : Site W a.val) : (e i).1≠a := (openLeftDeletedBlock a i.1).property
  have hM : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W a.val) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W 0
      (by have := a.isLt; omega)⟩
  apply openBoxResolventBlockMoment_le_of_step hW a _ c hac hAdj z hp hp' e he f j hM
  filter_upwards [ae_openMatrixLaw_supported W ℓ,ae_open_deletedBlock_det_ne_zero hW z a,
    ae_openRight_shifted_det_ne_zero hW a z] with A hA hMD hR
  have h := extractBlock_inv_openLeft_step (shiftedBandMatrix A z) a j
    (openPathSupportedMatrix_shift A hA z) hMD.1 hMD.2 hR
  change extractBlock (shiftedBandMatrix A z)⁻¹ a (openLeftBlock a j) =
    -(extractBlock (shiftedBandMatrix A z)⁻¹ a a*extractBlock (shiftedBandMatrix A z) a c*
      extractBlock (openLeftMatrix (shiftedBandMatrix A z) a)⁻¹ f j) at h
  rw [h,extractBlock_shiftedBandMatrix_of_ne A z hac]
  have hE : openLeftMatrix (shiftedBandMatrix A z) a=shiftedBandMatrix (A.submatrix e e) z :=
    submatrix_shiftedBandMatrix A z e
  rw [hE]

end NHBandPoisson
