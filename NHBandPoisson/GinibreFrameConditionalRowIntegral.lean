module

public import NHBandPoisson.GinibreComplexRowVolume
public import NHBandPoisson.GinibreFrameRankQuadratic
public import NHBandPoisson.GinibreFrameRankArray
public import NHBandPoisson.GinibreFrameRowHaarCancellation

/-! Free shear integration in a frozen triangular rank equals the
conditional Gaussian integral times the constraint density at zero. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "F" => Fin n × I
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix I I ℂ
local notation "V" => (Fin n → I → ℂ)

theorem isUnit_det_ginibreFrameClosingRowWeight (a : Fin n → ℝ) (x : Fin n → X) (i : J) :
    IsUnit (ginibreFrameClosingRowWeight a x i).det := by
  obtain ⟨hT,hD⟩ := ginibreFrameClosingRowWeight_lower_and_diag a x i
  rw [Matrix.det_of_isLowerTriangular _ hT]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun b _ ↦ by
    rw [hD]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

theorem surjective_ginibreFrameClosingUpperRowShift (a : Fin n → ℝ) (x : Fin n → X) :
    Function.Surjective (ginibreFrameClosingUpperRowShift a x) := by
  let E := ginibreFrameClosingRowWeight a x
  let L := (ginibreFrameFreeRowShift E).restrictScalars ℝ
  have hE := isUnit_det_sum_ginibreFrameClosingRowWeight a x
  have hLast := isUnit_det_ginibreFrameClosingRowWeight a x (Fin.last n)
  have hDet : L.det≠0 := by
    change ((ginibreFrameFreeRowShift E).restrictScalars ℝ).det≠0
    rw [det_real_ginibreFrameFreeRowShift_eq_ratio E hE]
    exact div_ne_zero (Complex.normSq_pos.mpr hLast.ne_zero).ne'
      (Complex.normSq_pos.mpr ((isUnit_ginibreFrameMeanWeight_det E hE).ne_zero)).ne'
  have hKer : LinearMap.ker L=⊥ := by
    by_contra h
    exact hDet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hL := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hKer)
  intro w
  obtain ⟨v,hv⟩ := hL (ginibreFrameConjugateRow w)
  refine ⟨ginibreFrameConjugateRow v,?_⟩
  change ginibreFrameConjugateRow (L (ginibreFrameConjugateRow (ginibreFrameConjugateRow v)))=w
  have hC (t : V) : ginibreFrameConjugateRow (ginibreFrameConjugateRow t)=t := by
    funext i j
    exact star_star _
  rw [hC,hv,hC]

def ginibreFrameClosedShearRow (a : Fin n → ℝ) (x : Fin n → X) (w : V) (p : J × I) : ℂ :=
  ((hermitianLastCoordinateSplitEquiv k)
    (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w) p.1)).2.1 p.2

theorem ginibreFrameConditionalRowCovariance_posDef (K : Matrix J J ℂ) (hK : K.PosDef)
    (a : Fin n → ℝ) (x : Fin n → X) : (ginibreFrameConditionalRowCovariance K a x).PosDef := by
  let e := ginibreFrameGaussianRowIndex n k
  let A := ginibreFrameClosingGaussianConstraint a x
  let S := ginibreFrameReindexedRowCovariance (k:=k) K
  have hS : S.PosDef := (hK.kronecker (Matrix.PosDef.one : (1:M).PosDef)).submatrix e.injective
  have hQ : (gaussianConstraintCovariance S A).PosDef := by
    change (gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K) A).PosDef
    rw [gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  exact posDef_gaussianConstraintFreeCovariance hS A
    (isUnit_det_ginibreFrameClosingGaussianConstraint_terminal a x) hQ

theorem ginibreFrameClosedShearRow_action_factor {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (a : Fin n → ℝ) (x : Fin n → X) (w : V) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let Q := gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x)
    let C := ginibreFrameConditionalRowCovariance K a x
    let E := ginibreFrameClosingRowWeight a x
    let R := ginibreComplexRowRealificationEquiv n k
    let u := ginibreComplexVectorRealification (ginibreFrameClosedShearRow a x w)
    (Complex.normSq (E (Fin.last n)).det)⁻¹*Real.exp (-W*ginibreCyclicShearRowEnergy q u) =
      (gaussianProperComplexDensity Q 0/gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0)*
        gaussianProperComplexDensity C (R w) := by
  intro K Q C E R u
  obtain ⟨z,hz⟩ := surjective_ginibreFrameClosingUpperRowShift a x w
  have h := ginibreFrameClosingGaussianDensity_action_factor hq hδ hδ' hBulk hW a x z
  dsimp only at h
  have hClose := ginibreFrameExtendClosedRow_eq_close a x z
  have hu : ginibreFrameExtendedUpperRow a x z=ginibreFrameClosedShearRow a x w := by
    unfold ginibreFrameExtendedUpperRow ginibreFrameClosedShearRow
    rw [hClose,hz]
    rfl
  have hA : (ginibreFrameClosingGaussianConstraint a x).toCols₂=(E (Fin.last n))ᴴ := by
    ext i j
    simp [ginibreFrameClosingGaussianConstraint,ginibreFrameGaussianRowIndex,
      ginibreRowConstraintMatrix,Matrix.conjTranspose_apply,E]
  have hTerm : ‖(ginibreFrameClosingGaussianConstraint a x).toCols₂.det‖^2=
      Complex.normSq (E (Fin.last n)).det := by
    rw [hA,Matrix.det_conjTranspose,Complex.star_def,Complex.norm_conj,Complex.normSq_eq_norm_sq]
  rw [hu,hz,← ginibreComplexRowRealificationEquiv_apply,hTerm] at h
  change gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0*
      Real.exp (-W*ginibreCyclicShearRowEnergy q u)=
    Complex.normSq (E (Fin.last n)).det*gaussianProperComplexDensity Q 0*
      gaussianProperComplexDensity C (R w) at h
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hD : gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0≠0 :=
    (gaussianProperComplexDensity_pos (hK.kronecker Matrix.PosDef.one) 0).ne'
  have hT : Complex.normSq (E (Fin.last n)).det≠0 :=
    (Complex.normSq_pos.mpr (isUnit_det_ginibreFrameClosingRowWeight a x _).ne_zero).ne'
  field_simp
  rw [neg_mul] at h
  linear_combination h

theorem lintegral_ginibreFrameClosedShearRow_eq_conditional {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (a : Fin n → ℝ) (x : Fin n → X) {f : V → ℝ≥0∞} (hf : Measurable f) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let Q := gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x)
    let C := ginibreFrameConditionalRowCovariance K a x
    let E := ginibreFrameClosingRowWeight a x
    let R := ginibreComplexRowRealificationEquiv n k
    (∫⁻ w, ENNReal.ofReal ((Complex.normSq (E (Fin.last n)).det)⁻¹*
        Real.exp (-W*ginibreCyclicShearRowEnergy q
          (ginibreComplexVectorRealification (ginibreFrameClosedShearRow a x w))))*f w) =
      ENNReal.ofReal (gaussianProperComplexDensity Q 0/gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0)*
        ∫⁻ v, f (R.symm v) ∂gaussianProperComplex C := by
  intro K Q C E R
  let c := gaussianProperComplexDensity Q 0/gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hQ : Q.PosDef := by
    change (gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x)).PosDef
    rw [gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  have hc : 0≤c := div_nonneg (gaussianProperComplexDensity_pos hQ _).le
    (gaussianProperComplexDensity_pos (hK.kronecker Matrix.PosDef.one) _).le
  have hC := ginibreFrameConditionalRowCovariance_posDef K hK a x
  have hD : Measurable (fun v ↦ ENNReal.ofReal (gaussianProperComplexDensity C v)) :=
    (continuous_gaussianProperComplexDensity C).measurable.ennreal_ofReal
  have hR : MeasurePreserving R := volume_preserving_ginibreComplexRowRealificationEquiv n k
  have hWeight (w : V) :
      (Complex.normSq (E (Fin.last n)).det)⁻¹*Real.exp (-W*ginibreCyclicShearRowEnergy q
        (ginibreComplexVectorRealification (ginibreFrameClosedShearRow a x w))) =
        c*gaussianProperComplexDensity C (R w) :=
    ginibreFrameClosedShearRow_action_factor hq hδ hδ' hBulk hW a x w
  simp_rw [hWeight,ENNReal.ofReal_mul hc,mul_assoc]
  have hfR : Measurable (fun v ↦ f (R.symm v)) := hf.comp R.symm.measurable
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gaussianProperComplex_eq_withDensity hC,
    lintegral_withDensity_eq_lintegral_mul _ hD hfR]
  simp only [Pi.mul_apply]
  have he : Measurable (fun v ↦ ENNReal.ofReal (gaussianProperComplexDensity C v)*f (R.symm v)) :=
    hD.mul hfR
  rw [← hR.lintegral_comp he]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

end NHBandPoisson
