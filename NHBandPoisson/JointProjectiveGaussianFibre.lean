module

public import NHBandPoisson.JointProjectiveSpectralWeight
public import NHBandPoisson.JointProjectiveReference

/-! The fixed-line Gaussian integral with the projective weights
factored out of its spectral Jacobian. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ENNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def jointAugmentedDetWeight (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (L R : Fin (n+1) → ℂ) : ℝ :=
  ‖(Y+Matrix.vecMulVec (fun j ↦ conj (L j)) (fun j ↦ conj (R j))).det‖^4

noncomputable def jointUnitSpectralWeight (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (L R : Fin (n+1) → ℂ) : ℝ :=
  jointAugmentedDetWeight Y L R*‖∑ j,L j*R j‖^2/jointNormalizedConstraintVolume S L R

theorem continuous_jointUnitSpectralWeight_matrix (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (L R : Fin (n+1) → ℂ) :
    Continuous (fun Y ↦ jointUnitSpectralWeight S Y L R) := by
  unfold jointUnitSpectralWeight jointAugmentedDetWeight
  exact ((continuous_id.add continuous_const).matrix_det.norm.pow 4 |>.mul continuous_const).div_const _

noncomputable def jointProjectiveVolumeWeight (a : Fin n → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((directionLengthSq (jointChartLine a))⁻¹^(n+1))

theorem measurable_jointProjectiveVolumeWeight : Measurable (jointProjectiveVolumeWeight (n:=n)) :=
  ENNReal.measurable_ofReal.comp ((((continuous_directionLengthSq.measurable.comp
    measurable_jointChartLine).inv).pow_const _))

noncomputable def jointGaussianFibreConstant (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] : ℝ≥0∞ :=
  ENNReal.ofReal ((3*(W:ℝ)/Real.pi)^Fintype.card (JointSupportedEntry S))*
    ENNReal.ofReal ((Real.pi/(3*(W:ℝ)))^Fintype.card (JointOffPivotEntry S))

set_option maxHeartbeats 2300000 in
theorem lintegral_jointAffineGaussianFibre_projective (W : ℕ) (hW : 0<W)
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (z : ℂ) (l r : Fin n → ℂ) (hl : ∀ j,l j≠0) (hr : ∀ j,r j≠0)
    {F : (JointSupportedEntry S → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    let g (f : JointOffPivotEntry S → ℂ) := (jointSeparatedCoordinatesEquiv S hS).symm ((z,l),(r,f))
    let C := jointSquareEigenpairChart S hS
    let B := jointConstraintGraphMatrix S hS (jointChartLine l) (jointChartLine r)
    let P := kernelCoordinateProjection B
    let s := jointSpectralDiagonalEntries S z
    let L := normalizedGaussianDirection (jointChartLine l)
    let R := normalizedGaussianDirection (jointChartLine r)
    (∫⁻ f, ENNReal.ofReal |(fderiv ℝ C (g f)).det| *
        (jointGaussianEntriesDensity W S (C (g f))*F (B*ᵥf)))=
      jointGaussianFibreConstant W S*
        (jointProjectiveVolumeWeight l*jointProjectiveVolumeWeight r)*
        ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (s-P*ᵥs)))*
        ∫⁻ x, ENNReal.ofReal (jointUnitSpectralWeight S (jointMatrixOfEntries S (P*ᵥ(x-s))) L R)*
          F (P*ᵥ(x-s)) ∂Measure.pi (fun _ : JointSupportedEntry S ↦ entryLaw W) := by
  intro g C B P s L R
  let l' := jointChartLine l
  let r' := jointChartLine r
  let T := jointTrimmedConstraintMatrix S l' r'
  let d := (T*Tᴴ).det.re
  let D := ENNReal.ofReal d
  let μ := Measure.pi (fun _ : JointSupportedEntry S ↦ entryLaw W)
  let Y (x : JointSupportedEntry S → ℂ) := jointMatrixOfEntries S (P*ᵥ(x-s))
  let G (x : JointSupportedEntry S → ℂ) := ENNReal.ofReal (jointAffineSpectralNumerator (Y x))*F (P*ᵥ(x-s))
  let H (x : JointSupportedEntry S → ℂ) := ENNReal.ofReal (jointUnitSpectralWeight S (Y x) L R)*F (P*ᵥ(x-s))
  let E := ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (s-P*ᵥs)))
  have hd : 0<d := jointTrimmedConstraintGram_det_re_pos S hS l' r' (jointChartLine_nonzero hl) (jointChartLine_nonzero hr)
  have hP : Continuous (fun x ↦ P*ᵥ(x-s)) := continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp
      (measurable_jointAffineSpectralNumerator.comp ((continuous_jointMatrixOfEntries S).comp hP).measurable)).mul
      (hF.comp hP.measurable)
  have hH : Measurable H := (ENNReal.measurable_ofReal.comp
      ((continuous_jointUnitSpectralWeight_matrix S L R).comp ((continuous_jointMatrixOfEntries S).comp hP)).measurable).mul
      (hF.comp hP.measurable)
  have hProj (x : JointSupportedEntry S → ℂ) :
      D⁻¹*G x=(jointProjectiveVolumeWeight l*jointProjectiveVolumeWeight r)*H x := by
    have hY := (jointConstraintGraph_range S hS l' r' (jointChartLine_nonzero hl) (jointChartLine_nonzero hr)
      (P*ᵥ(x-s))).mp (kernelCoordinateProjection_mem B (x-s))
    have hL : l' (Fin.last n)=1 := Fin.snoc_last ..
    have hR : r' (Fin.last n)=1 := Fin.snoc_last ..
    have h := jointProjectiveSpectralWeight_eq S (Y x) l' r' hL hR hY.2 hY.1
    unfold G H
    rw [← mul_assoc,← ENNReal.div_eq_inv_mul,← ENNReal.ofReal_div_of_pos hd]
    change ENNReal.ofReal (jointAffineSpectralNumerator (Y x)/d)*F (P*ᵥ(x-s))=_
    rw [h]
    change ENNReal.ofReal ((directionLengthSq l')⁻¹^(n+1)*(directionLengthSq r')⁻¹^(n+1)*
      jointUnitSpectralWeight S (Y x) L R)*F (P*ᵥ(x-s))=_
    have h₁ : 0≤(directionLengthSq l')⁻¹^(n+1) := by positivity [directionLengthSq_nonneg l']
    have h₂ : 0≤(directionLengthSq r')⁻¹^(n+1) := by positivity [directionLengthSq_nonneg r']
    rw [ENNReal.ofReal_mul (mul_nonneg h₁ h₂),ENNReal.ofReal_mul h₁,mul_assoc]
    rfl
  let I := ∫⁻ f, ENNReal.ofReal |(fderiv ℝ C (g f)).det| *
        (jointGaussianEntriesDensity W S (C (g f))*F (B*ᵥf))
  have hI : D*I=jointGaussianFibreConstant W S*E*(∫⁻ x,G x ∂μ) := by
    calc
      _=ENNReal.ofReal ((3*(W:ℝ)/Real.pi)^Fintype.card (JointSupportedEntry S))*
        (E*(ENNReal.ofReal ((Real.pi/(3*(W:ℝ)))^Fintype.card (JointOffPivotEntry S))*
          ∫⁻ x,G x ∂μ)) := lintegral_jointAffineGaussianFibre W hW S hS z l r hl hr hF
      _=_ := by unfold jointGaussianFibreConstant; ac_rfl
  change I=jointGaussianFibreConstant W S*_ * E*(∫⁻ x,H x ∂μ)
  calc
    _=D⁻¹*(D*I) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,one_mul]
    _=jointGaussianFibreConstant W S*E*(D⁻¹*(∫⁻ x,G x ∂μ)) := by rw [hI]; ac_rfl
    _=_ := by
      rw [← lintegral_const_mul _ hG,lintegral_congr hProj,lintegral_const_mul _ hH]
      ac_rfl

end NHBandPoisson
