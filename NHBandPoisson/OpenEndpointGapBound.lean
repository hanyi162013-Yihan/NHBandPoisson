module

public import NHBandPoisson.OpenGapBondMoment
public import NHBandPoisson.RegularOpenGapLayout

/-! The endpoint moment on any open path is controlled by its chosen
gap partition. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openGapMomentBoundAt (W r : ℕ) (z : ℂ) (p : ℝ) (J : ℝ≥0∞) : ℝ≥0∞ :=
  if hr : 0<r then
    J*openEndpointMoment W r hr z p*J
  else J

theorem lintegral_openGapKeptCorner_le_of_bounds (g : Fin (n+1) → ℕ) (hW : 0<W)
    (z : ℂ) {p : ℝ} (hp : 0<p) (K J : ℝ≥0∞)
    (hDiag : ∀ M : Matrix (Fin W) (Fin W) ℂ,
      (∫⁻ Y, squareMassPower p (M+extractBlock Y 0 0)⁻¹ ∂denseBoxLaw W W 1)≤K)
    (hBond : (∫⁻ A, squareMassPower p A ∂denseBoxLaw W W 1)≤J) :
    (∫⁻ A, squareMassPower p
        (extractBlock (shiftedBandMatrix A z)⁻¹ (openGapKept g 0) (openGapKept g (Fin.last n)))
      ∂openMatrixLaw W (openGapCells g)) ≤
    K *
      ∏ e : Fin n, K * openGapMomentBoundAt W (g e.castSucc) z p J := by
  let B := K
  refine (lintegral_openGapKeptCorner_le_bondProduct_of_bound g hW z hp K hDiag).trans ?_
  rw [lintegral_openGapBondProduct_eq]
  change B^(n+1)*_ ≤ B*(∏ e : Fin n, B*openGapMomentBoundAt W (g e.castSucc) z p J)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ',
    ← mul_assoc]
  gcongr with e _
  by_cases he : 0<g e.castSucc
  · rw [openGapMomentBoundAt,dite_eq_left he]
    exact lintegral_openGapBond_nonempty_le_of_bound g e he z hp.le J hBond
  · rw [openGapMomentBoundAt,dite_eq_right he]
    exact lintegral_openGapBond_empty_le_of_bound g e (Nat.eq_zero_of_not_pos he) z p J hBond

theorem openEndpointMoment_le_gapLayout_of_bounds (g : Fin (n+1) → ℕ) (hg : g (Fin.last n)=0)
    (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (K J : ℝ≥0∞)
    (hDiag : ∀ M : Matrix (Fin W) (Fin W) ℂ,
      (∫⁻ Y, squareMassPower p (M+extractBlock Y 0 0)⁻¹ ∂denseBoxLaw W W 1)≤K)
    (hBond : (∫⁻ A, squareMassPower p A ∂denseBoxLaw W W 1)≤J) :
    openEndpointMoment W (openGapCells g) (Nat.zero_lt_of_lt (openGapKept g 0).isLt) z p ≤
      K *
        ∏ e : Fin n, K * openGapMomentBoundAt W (g e.castSucc) z p J := by
  have hLast : openGapKept g (Fin.last n) =
      (⟨openGapCells g-1,by have := (openGapKept g 0).isLt; omega⟩ : Fin (openGapCells g)) := by
    apply Fin.ext
    have h := openGapKept_last g hg
    change (openGapKept g (Fin.last n)).val=openGapCells g-1
    omega
  have h := lintegral_openGapKeptCorner_le_of_bounds g hW z hp K J hDiag hBond
  rw [openGapKept_zero,hLast] at h
  exact h

theorem openEndpointMoment_le_regularLayout_of_bounds (k q s : ℕ) (hW : 0<W) (z : ℂ)
    {p : ℝ} (hp : 0<p) (K J : ℝ≥0∞)
    (hDiag : ∀ M : Matrix (Fin W) (Fin W) ℂ,
      (∫⁻ Y, squareMassPower p (M+extractBlock Y 0 0)⁻¹ ∂denseBoxLaw W W 1)≤K)
    (hBond : (∫⁻ A, squareMassPower p A ∂denseBoxLaw W W 1)≤J) :
    openEndpointMoment W (q*(k+1)+(s+1)+1) (by omega) z p ≤
      K *
      (K*openGapMomentBoundAt W k z p J)^q*
      (K*openGapMomentBoundAt W s z p J) := by
  have h := openEndpointMoment_le_gapLayout_of_bounds (regularOpenGapLengths k q s)
    (regularOpenGapLengths_last k q s) hW z hp K J hDiag hBond
  rw [regularOpenGapLengths_prod (fun r ↦ K*openGapMomentBoundAt W r z p J)] at h
  simpa only [openGapCells_regular,mul_assoc] using h

noncomputable def openGapMomentBound (W r : ℕ) (z : ℂ) (p : ℝ) : ℝ≥0∞ :=
  if hr : 0<r then
    ENNReal.ofReal (2*(W : ℝ))*openEndpointMoment W r hr z p*ENNReal.ofReal (2*(W : ℝ))
  else ENNReal.ofReal (2*(W : ℝ))

theorem lintegral_openGapKeptCorner_le (g : Fin (n+1) → ℕ) (hW : 0<W)
    (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ A, squareMassPower p
        (extractBlock (shiftedBandMatrix A z)⁻¹ (openGapKept g 0) (openGapKept g (Fin.last n)))
      ∂openMatrixLaw W (openGapCells g)) ≤
    gaussianDiagonalInverseBound W W p *
      ∏ e : Fin n, gaussianDiagonalInverseBound W W p * openGapMomentBound W (g e.castSucc) z p :=
  lintegral_openGapKeptCorner_le_of_bounds g hW z hp _ _
    (fun M ↦ lintegral_denseDiagonalInverseBlock_le hW M hp hp')
    (lintegral_denseJoiningBond_le hW hp.le hp'.le)

theorem openEndpointMoment_le_gapLayout (g : Fin (n+1) → ℕ) (hg : g (Fin.last n)=0)
    (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    openEndpointMoment W (openGapCells g) (Nat.zero_lt_of_lt (openGapKept g 0).isLt) z p ≤
      gaussianDiagonalInverseBound W W p *
        ∏ e : Fin n, gaussianDiagonalInverseBound W W p * openGapMomentBound W (g e.castSucc) z p :=
  openEndpointMoment_le_gapLayout_of_bounds g hg hW z hp _ _
    (fun M ↦ lintegral_denseDiagonalInverseBlock_le hW M hp hp')
    (lintegral_denseJoiningBond_le hW hp.le hp'.le)

theorem openEndpointMoment_le_regularLayout (k q s : ℕ) (hW : 0<W) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) :
    openEndpointMoment W (q*(k+1)+(s+1)+1) (by omega) z p ≤
      gaussianDiagonalInverseBound W W p *
      (gaussianDiagonalInverseBound W W p*openGapMomentBound W k z p)^q*
      (gaussianDiagonalInverseBound W W p*openGapMomentBound W s z p) :=
  openEndpointMoment_le_regularLayout_of_bounds k q s hW z hp _ _
    (fun M ↦ lintegral_denseDiagonalInverseBlock_le hW M hp hp')
    (lintegral_denseJoiningBond_le hW hp.le hp'.le)

theorem openMatrixLaw_single_eq_dense (W : ℕ) : openMatrixLaw W 1=denseBoxLaw W W 1 := by
  let e := openJoiningEntryEmbedding W (Or.inl (rfl : (0 : Fin 1)=0))
  let f (x : OpenDirectedEntry W 1 → ℂ) := fun j ↦ x (e j)
  have hf := measurePreserving_pi_restrict_embedding e (entryLaw W)
  have h : assembleOpen (W := W) (ℓ := 1)=assembleDenseBox ∘ f := by
    funext x i j
    have hi : i.1=0 := Subsingleton.elim _ _
    have hj : j.1=0 := Subsingleton.elim _ _
    have hs : OpenAdjacent i.1 j.1 := Or.inl (hi.trans hj.symm)
    simp only [assembleOpen,dite_eq_left hs,Function.comp_apply,assembleDenseBox,f]
    congr 1
    exact Subtype.ext (Prod.ext (Prod.ext hi rfl) (Prod.ext hj rfl))
  unfold openMatrixLaw denseBoxLaw
  rw [h,← Measure.map_map (continuous_assembleDenseBox W 1).measurable hf.measurable]
  exact congrArg (fun μ ↦ μ.map assembleDenseBox) hf.map_eq

theorem openEndpointMoment_one_le (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    openEndpointMoment W 1 (by decide) z p ≤ gaussianDiagonalInverseBound W W p := by
  let e := oneBlockSiteEquiv W
  let S : Matrix (Fin W) (Fin W) ℂ := z • 1
  have h (A : BandMatrix W 1) : (shiftedBandMatrix A z)⁻¹.submatrix
      (openGapFirstSiteEmbedding W (by decide : 0<1)) (openGapLastSiteEmbedding W (by decide : 0<1)) =
      (-S+extractBlock A 0 0)⁻¹ := by
    change (shiftedBandMatrix A z)⁻¹.submatrix e e=_
    rw [← Matrix.inv_submatrix_equiv]
    change ((shiftedBandMatrix A z).submatrix e.toEmbedding e.toEmbedding)⁻¹=_
    rw [submatrix_shiftedBandMatrix A z e.toEmbedding]
    congr 1
    change extractBlock A 0 0-S=-S+extractBlock A 0 0
    abel
  unfold openEndpointMoment
  rw [openMatrixLaw_single_eq_dense]
  simp_rw [h,squareMassPower]
  exact lintegral_denseDiagonalInverseBlock_le hW (-S) hp hp'

end NHBandPoisson
