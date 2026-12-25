module

public import NHBandPoisson.BoxIntervalMinorGreenMoment

/-! Minor Green entries are local at either end in open and periodic boxes. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

def BoxMinorEntryDecay (μ : Measure (BandMatrix W ℓ)) (d : Fin ℓ → Fin ℓ → ℕ)
    (z : ℂ) (a : Site W ℓ) (q C c : ℝ) : Prop :=
  ∀ x y : DeletedSite a, (∫⁻ A, scalarSquarePower q (boxMinorGreenEntry z a x y A) ∂μ)≤
    ENNReal.ofReal (C*(W:ℝ)^38*Real.exp (-c*d x.val.1 y.val.1/W))

theorem BoxMinorEntryDecay.le_prefactor {μ : Measure (BandMatrix W ℓ)}
    {d : Fin ℓ → Fin ℓ → ℕ} {z : ℂ} {a : Site W ℓ} {q C c : ℝ}
    (h : BoxMinorEntryDecay μ d z a q C c) (hC : 0≤C) (hc : 0≤c) (x y : DeletedSite a) :
    (∫⁻ A, scalarSquarePower q (boxMinorGreenEntry z a x y A) ∂μ)≤ENNReal.ofReal (C*(W:ℝ)^38) := by
  refine (h x y).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity)) (by positivity))

theorem lintegral_openIntervalMinorGreenDifference_le (hW : 0<W) (z : ℂ) (s : ℕ) (hr : s+r≤ℓ)
    (a : Site W r) (x y : DeletedSite a) (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      OpenAdjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.val.1 u.1) :
    (∫⁻ A, scalarSquarePower (q/3) (boxIntervalMinorGreenDifference (boxIntervalSiteEmbedding W s hr) z a x y A)
      ∂openMatrixLaw W ℓ)≤ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^79*Real.exp (-(c/3)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) (openMatrixLaw W ℓ)
      (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  exact lintegral_boxIntervalMinorGreenDifference_le OpenAdjacent hW z e a x y D hNear
    (card_restrictionCrossingPairs_le OpenAdjacent e (openAdjacent_intervalExterior_boundary s hr)
      card_open_minorBlockNeighbors_le_two) hq hq' hC hc hMap (ae_openMatrixLaw_supported W ℓ)
    (ae_openShiftedPrincipalMinor_ne_zero hW z (e a)) hSub (hFull.le_prefactor hC.le hc)

theorem lintegral_ringIntervalMinorGreenDifference_le (hW : 0<W) (z : ℂ) (s : ℕ)
    (hr : s+r≤m+3) (hr' : r<m+3)
    (a : Site W r) (x y : DeletedSite a) (D : ℕ) {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior (boxIntervalSiteEmbedding W s hr),
      Adjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1 → D≤openBlockDistance x.val.1 u.1) :
    (∫⁻ A, scalarSquarePower (q/3) (boxIntervalMinorGreenDifference (boxIntervalSiteEmbedding W s hr) z a x y A)
      ∂matrixLaw W (m+3))≤ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^79*Real.exp (-(c/3)*D/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  have hMap : MeasurePreserving (fun A : BandMatrix W (m+3) ↦ A.submatrix e e) (matrixLaw W (m+3))
      (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_boxInterval W s hr hr'⟩
  exact lintegral_boxIntervalMinorGreenDifference_le Adjacent hW z e a x y D hNear
    (card_restrictionCrossingPairs_le Adjacent e (adjacent_intervalExterior_boundary s hr)
      card_ring_minorBlockNeighbors_le_two) hq hq' hC hc hMap (ae_ringMatrixLaw_supported W (m+3))
    (ae_ringShiftedPrincipalMinor_ne_zero hW z (e a)) hSub (hFull.le_prefactor hC.le hc)

theorem boxMinorGreenEntry_transpose (z : ℂ) (a : Site W ℓ) (x y : DeletedSite a) (A : BandMatrix W ℓ) :
    boxMinorGreenEntry z a x y Aᵀ=boxMinorGreenEntry z a y x A := by
  unfold boxMinorGreenEntry
  rw [shiftedBandMatrix_transpose]
  have h : principalMinor (shiftedBandMatrix A z)ᵀ a =
      (principalMinor (shiftedBandMatrix A z) a)ᵀ := rfl
  rw [h,← Matrix.transpose_nonsing_inv]
  rfl

theorem boxIntervalMinorGreenDifference_transpose (e : Site W r ↪ Site W ℓ) (z : ℂ)
    (a : Site W r) (x y : DeletedSite a) (A : BandMatrix W ℓ) :
    boxIntervalMinorGreenDifference e z a x y Aᵀ=boxIntervalMinorGreenDifference e z a y x A := by
  unfold boxIntervalMinorGreenDifference
  rw [← Matrix.transpose_submatrix,boxMinorGreenEntry_transpose,boxMinorGreenEntry_transpose]

theorem lintegral_boxIntervalMinorGreenDifference_swap (μ : Measure (BandMatrix W ℓ))
    (hTranspose : μ.map Matrix.transpose=μ) (p : ℝ) (e : Site W r ↪ Site W ℓ) (z : ℂ)
    (a : Site W r) (x y : DeletedSite a) :
    (∫⁻ A, scalarSquarePower p (boxIntervalMinorGreenDifference e z a x y A) ∂μ) =
      (∫⁻ A, scalarSquarePower p (boxIntervalMinorGreenDifference e z a y x A) ∂μ) := by
  let F (A : BandMatrix W ℓ) := scalarSquarePower p (boxIntervalMinorGreenDifference e z a x y A)
  have hF : Measurable F := (measurable_scalarSquarePower p).comp
    (measurable_boxIntervalMinorGreenDifference e z a x y)
  have hM : MeasurePreserving (Matrix.transpose : BandMatrix W ℓ → BandMatrix W ℓ) μ μ :=
    ⟨continuous_id.matrix_transpose.measurable,hTranspose⟩
  simpa only [F,boxIntervalMinorGreenDifference_transpose] using (hM.lintegral_comp hF).symm

end NHBandPoisson
