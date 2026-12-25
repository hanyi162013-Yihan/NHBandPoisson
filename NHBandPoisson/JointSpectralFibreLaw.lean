module

public import NHBandPoisson.JointProjectedDetPhase

/-! The normalized joint spectral weight for tests of the two lines
and the spectral location. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate NNReal ENNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def jointSpectralFibreWeight (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j,JointScalarPivot i j → S i j) (z : ℂ) (l r : Fin (n+1) → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖∑ j,l j*r j‖^2/jointNormalizedConstraintVolume S l r)*
    jointProjectedDetFibre W S hS z l r

theorem measurable_jointSpectralFibreWeight (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j,JointScalarPivot i j → S i j) :
    Measurable (fun p : ℂ × JointLinePair n ↦ jointSpectralFibreWeight W S hS p.1 p.2.1 p.2.2) := by
  let X := ℂ × JointLinePair n
  have hA : Measurable (fun p : X ↦ ∑ j,p.2.1 j*p.2.2 j) :=
    Finset.measurable_sum _ (fun j _ ↦ ((measurable_pi_apply j).comp measurable_snd.fst).mul
      ((measurable_pi_apply j).comp measurable_snd.snd))
  have hB : Measurable (fun p : X ↦ jointNormalizedConstraintVolume S p.2.1 p.2.2) :=
    (continuous_jointNormalizedConstraintVolume S).measurable.comp measurable_snd
  exact (ENNReal.measurable_ofReal.comp ((hA.norm.pow_const 2).div hB)).mul
    (measurable_jointProjectedDetFibre W S hS)

theorem jointSpectralFibreWeight_unit_smul (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j,JointScalarPivot i j → S i j) (z : ℂ) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    jointSpectralFibreWeight W S hS z (a • l) (b • r)=jointSpectralFibreWeight W S hS z l r := by
  have h : (∑ j,(a • l) j*(b • r) j)=(a*b)*(∑ j,l j*r j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by simp only [Pi.smul_apply,smul_eq_mul]; ring)
  unfold jointSpectralFibreWeight
  rw [jointProjectedDetFibre_unit_smul W S hS z l r hl hr ha hb,
    jointNormalizedConstraintVolume_unit_smul S l r ha hb,h,norm_mul,norm_mul,ha,hb,one_mul,one_mul]

set_option maxHeartbeats 2200000 in
theorem lintegral_jointAffineGaussianFibre_lineTest (W : ℕ) (hW : 0<W)
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (z : ℂ) (l r : Fin n → ℂ) (hl : ∀ j,l j≠0) (hr : ∀ j,r j≠0) (A : ℝ≥0∞) :
    let g (f : JointOffPivotEntry S → ℂ) := (jointSeparatedCoordinatesEquiv S hS).symm ((z,l),(r,f))
    let C := jointSquareEigenpairChart S hS
    let L := normalizedGaussianDirection (jointChartLine l)
    let R := normalizedGaussianDirection (jointChartLine r)
    (∫⁻ f, ENNReal.ofReal |(fderiv ℝ C (g f)).det| *
        (jointGaussianEntriesDensity W S (C (g f))*A))=
      jointGaussianFibreConstant W S*
        (jointProjectiveVolumeWeight l*jointProjectiveVolumeWeight r)*
        (jointSpectralFibreWeight W S hS z L R*A) := by
  intro g C L R
  let l' := jointChartLine l
  let r' := jointChartLine r
  let P := kernelCoordinateProjection (jointConstraintGraphMatrix S hS l' r')
  let s := jointSpectralDiagonalEntries S z
  let μ := Measure.pi (fun _ : JointSupportedEntry S ↦ entryLaw W)
  let Y (x : JointSupportedEntry S → ℂ) := jointMatrixOfEntries S (P*ᵥ(x-s))
  let a := ENNReal.ofReal (‖∑ j,L j*R j‖^2/jointNormalizedConstraintVolume S L R)
  let b (x : JointSupportedEntry S → ℂ) := ENNReal.ofReal (jointAugmentedDetWeight (Y x) L R)
  have hProj : kernelCoordinateProjection (jointConstraintGraphMatrix S hS L R)=P :=
    jointConstraintProjection_normalized S hS l' r' (jointChartLine_nonzero hl) (jointChartLine_nonzero hr)
  have hb : Measurable b := by
    let f (x : JointSupportedEntry S → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × JointLinePair n := (Y x,L,R)
    have hY : Continuous Y := (continuous_jointMatrixOfEntries S).comp
      (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))
    have hf : Measurable f := hY.measurable.prodMk measurable_const
    change Measurable (ENNReal.ofReal ∘ ((fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × JointLinePair n ↦
      jointAugmentedDetWeight p.1 p.2.1 p.2.2) ∘ f))
    exact ENNReal.measurable_ofReal.comp (measurable_jointAugmentedDetWeight.comp hf)
  have hB (x : JointSupportedEntry S → ℂ) :
      ENNReal.ofReal (jointUnitSpectralWeight S (Y x) L R)*A=a*(b x*A) := by
    unfold jointUnitSpectralWeight
    rw [mul_div_assoc,ENNReal.ofReal_mul (show 0≤jointAugmentedDetWeight (Y x) L R from by
      unfold jointAugmentedDetWeight; positivity)]
    unfold a b
    ac_rfl
  rw [lintegral_jointAffineGaussianFibre_projective W hW S hS z l r hl hr
    (F:=fun _ ↦ A) measurable_const]
  change _*(∫⁻ x,ENNReal.ofReal (jointUnitSpectralWeight S (Y x) L R)*A ∂μ)=_
  rw [lintegral_congr hB,lintegral_const_mul _ (hb.mul_const _),lintegral_mul_const _ hb]
  unfold jointSpectralFibreWeight jointProjectedDetFibre
  rw [hProj]
  let E := ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*directionLengthSq (s-P*ᵥs)))
  change jointGaussianFibreConstant W S*(jointProjectiveVolumeWeight l*jointProjectiveVolumeWeight r)*
    E*(a*((∫⁻ x,b x ∂μ)*A))=jointGaussianFibreConstant W S*
    (jointProjectiveVolumeWeight l*jointProjectiveVolumeWeight r)*((a*(E*(∫⁻ x,b x ∂μ)))*A)
  ac_rfl

end NHBandPoisson
