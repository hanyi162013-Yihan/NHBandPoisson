module

public import NHBandPoisson.SchurFlagOrthonormalFrame
public import NHBandPoisson.GaussianRowArrayTranspose
public import NHBandPoisson.GaussianUnitary
public import NHBandPoisson.EntryMarginals

/-! Gaussian columns and Haar unitary columns have the same average
for functions of their ordered flag. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise NNReal ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ

theorem measurePreserving_unitary_mul_circularGaussianColumnArray
    (σ : ℝ≥0) (U : ComplexUnitary R) :
    MeasurePreserving (fun X : V ↦ U.val * X)
      (circularGaussianRowArrayLaw R (Fin k) σ) (circularGaussianRowArrayLaw R (Fin k) σ) := by
  let μ := Measure.pi (fun _ : R ↦ circularGaussian σ)
  let f (x : R → ℂ) := U.val *ᵥ x
  have hf : MeasurePreserving f μ μ :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      map_circularGaussian_pi_mulVec σ U.val (complexUnitary_mul_conjTranspose U)⟩
  have hp : MeasurePreserving (fun X : Matrix (Fin k) R ℂ ↦ fun i ↦ f (X i))
      (circularGaussianRowArrayLaw (Fin k) R σ) (circularGaussianRowArrayLaw (Fin k) R σ) :=
    measurePreserving_pi _ _ (fun _ ↦ hf)
  have h₁ := measurePreserving_transpose_circularGaussianRowArray (I := R) (J := Fin k) σ
  have h₂ := measurePreserving_transpose_circularGaussianRowArray (I := Fin k) (J := R) σ
  convert h₂.comp (hp.comp h₁) using 1
  funext X
  ext i j
  rfl

theorem ae_gaussianColumns_mem_schurFlagGaussianFrameRange {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∀ᵐ X ∂circularGaussianRowArrayLaw R (Fin k) σ, X ∈ schurFlagGaussianFrameRange k m := by
  change ∀ᵐ X ∂circularGaussianRowArrayLaw R (Fin k) σ, ∀ j, (flagLeadingMinor X j).det ≠ 0
  rw [ae_all_iff]
  intro j
  let I := Fin (j.val+1)
  let e : I ↪ R := (flagPrefixIndex j).trans ⟨Sum.inl,Sum.inl_injective⟩
  let d := flagPrefixIndex j
  let μ := Measure.pi (fun _ : Fin k ↦ circularGaussian σ)
  have hR := measurePreserving_pi_restrict_embedding e μ
  have hC : MeasurePreserving (fun X : Matrix I (Fin k) ℂ ↦ X.submatrix id d)
      (circularGaussianRowArrayLaw I (Fin k) σ) (circularGaussianRowArrayLaw I I σ) :=
    measurePreserving_pi _ _ (fun _ ↦ measurePreserving_pi_restrict_embedding d (circularGaussian σ))
  exact (hC.comp hR).quasiMeasurePreserving.ae
    (ae_gaussianRowArray_submatrix_det_ne_zero hσ (Function.Embedding.refl I))

theorem exists_schurFlagGaussianColumns_unitary_mul
    (X : V) (hX : X ∈ schurFlagGaussianFrameRange k m) :
    ∃ U : ComplexUnitary R, ∃ T : Matrix (Fin k) (Fin k) ℂ,
      T.IsUpperTriangular ∧ T.det ≠ 0 ∧ schurFlagUnitaryColumns U * T = X := by
  obtain ⟨x, hx, hFrame⟩ := schurFlagGaussianFrame_surjOn hX
  obtain ⟨U,T,hT,hDet,hUT⟩ := exists_schurFlagOrthonormalFrame x
  let B := schurFlagUpperDirection k m x
  refine ⟨U,T*B,hT.mul (schurFlagUpperDirection_isUpperTriangular x),?_,?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hDet hx
  · rw [← Matrix.mul_assoc,hUT]
    exact hFrame

theorem schurFlagUnitaryColumns_mul (U U' : ComplexUnitary R) :
    schurFlagUnitaryColumns (U * U') = U.val * schurFlagUnitaryColumns U' := by
  ext i j
  rfl

/-- Haar averaging identifies Gaussian and flag averages whenever the
left unitary orbit of almost every Gaussian column field admits a flag readout. -/
theorem lintegral_gaussianColumns_eq_haarFlag_of_orbits {σ : ℝ≥0}
    (F : V → ℝ≥0∞) (hF : Measurable F)
    (hMatch : ∀ᵐ X ∂circularGaussianRowArrayLaw R (Fin k) σ,∃ Q : ComplexUnitary R,
      ∀ U : ComplexUnitary R,F (U.val*X)=F (schurFlagUnitaryColumns (U*Q))) :
    (∫⁻ X, F X ∂circularGaussianRowArrayLaw R (Fin k) σ) =
      ∫⁻ U, F (schurFlagUnitaryColumns U) ∂complexUnitaryHaar R := by
  let μ := circularGaussianRowArrayLaw R (Fin k) σ
  let ν := complexUnitaryHaar R
  let G (p : ComplexUnitary R × V) := F (p.1.val * p.2)
  have hG : Measurable G := hF.comp
    (((continuous_subtype_val.comp continuous_fst).matrix_mul continuous_snd).measurable)
  have hLeft (U : ComplexUnitary R) : (∫⁻ X, G (U,X) ∂μ) = ∫⁻ X, F X ∂μ :=
    (measurePreserving_unitary_mul_circularGaussianColumnArray σ U).lintegral_comp hF
  have hRight : ∀ᵐ X ∂μ, (∫⁻ U, G (U,X) ∂ν) = ∫⁻ U, F (schurFlagUnitaryColumns U) ∂ν := by
    filter_upwards [hMatch] with X hX
    obtain ⟨U,hU⟩ := hX
    have hfix (U' : ComplexUnitary R) : G (U',X)=F (schurFlagUnitaryColumns (U'*U)) := hU U'
    have hm : Measurable (fun U : ComplexUnitary R ↦ F (schurFlagUnitaryColumns U)) :=
      hF.comp (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
    simp_rw [hfix]
    exact (measurePreserving_mul_right ν U).lintegral_comp hm
  calc
    _ = ∫⁻ (p : ComplexUnitary R × V), G p ∂ν.prod μ := by
      rw [lintegral_prod _ hG.aemeasurable]
      simp_rw [hLeft,lintegral_const,measure_univ,mul_one]
      rfl
    _ = _ := by
      rw [lintegral_prod_symm _ hG.aemeasurable,lintegral_congr_ae hRight,
        lintegral_const,measure_univ,mul_one]

/-- A measurable function of the ordered flag has the same Gaussian and Haar
averages. The hypothesis states invariance under a nonsingular upper factor. -/
theorem lintegral_gaussianColumns_eq_haarFlag {σ : ℝ≥0} (hσ : σ ≠ 0)
    (F : V → ℝ≥0∞) (hF : Measurable F)
    (hInv : ∀ (X : V) (T : Matrix (Fin k) (Fin k) ℂ), T.IsUpperTriangular →
      T.det ≠ 0 → F (X*T) = F X) :
    (∫⁻ X, F X ∂circularGaussianRowArrayLaw R (Fin k) σ) =
      ∫⁻ U, F (schurFlagUnitaryColumns U) ∂complexUnitaryHaar R := by
  apply lintegral_gaussianColumns_eq_haarFlag_of_orbits F hF
  filter_upwards [ae_gaussianColumns_mem_schurFlagGaussianFrameRange (k:=k) (m:=m) hσ] with X hX
  obtain ⟨U,T,hT,hDet,hUT⟩ := exists_schurFlagGaussianColumns_unitary_mul X hX
  refine ⟨U,fun U' ↦ ?_⟩
  rw [← hUT,← Matrix.mul_assoc,← schurFlagUnitaryColumns_mul,hInv _ T hT hDet]

end NHBandPoisson
