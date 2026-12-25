module

public import NHBandPoisson.SchurFlagHaarChart
public import NHBandPoisson.SchurFlagRowBasisChange

/-! Almost-sure invertibility of the fixed Schur pivot minors under Haar. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise NNReal ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ

private theorem ae_gaussianColumns_submatrix_det_ne_zero {σ : ℝ≥0} (hσ : σ ≠ 0) (e : Fin k ↪ R) :
    ∀ᵐ X ∂circularGaussianRowArrayLaw R (Fin k) σ, (X.submatrix e id).det ≠ 0 := by
  have hR := measurePreserving_pi_restrict_embedding e (Measure.pi (fun _ : Fin k ↦ circularGaussian σ))
  exact hR.quasiMeasurePreserving.ae
    (ae_gaussianRowArray_submatrix_det_ne_zero hσ (Function.Embedding.refl (Fin k)))

/-- A full-measure Gaussian flag event invariant under upper basis changes
has full Haar measure. -/
theorem ae_haarFlag_of_ae_gaussianColumns {s : Set V} (hs : MeasurableSet s)
    (hInv : ∀ (X : V) (T : Matrix (Fin k) (Fin k) ℂ), T.IsUpperTriangular →
      T.det ≠ 0 → (X*T ∈ s ↔ X ∈ s))
    (hFull : ∀ᵐ X ∂circularGaussianRowArrayLaw R (Fin k) (1/2), X ∈ s) :
    ∀ᵐ U ∂complexUnitaryHaar R, schurFlagUnitaryColumns U ∈ s := by
  let F := sᶜ.indicator (fun _ : V ↦ (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hs.compl
  have hh := lintegral_gaussianColumns_eq_haarFlag (σ := 1/2) (by norm_num) F hF
    (fun X T hT hDet ↦ by
      have he := hInv X T hT hDet
      by_cases h : X ∈ s
      · simp [F,h,he.mpr h]
      · have hn : X*T ∉ s := fun ht ↦ h (he.mp ht)
        simp [F,h,hn])
  have hz : (∫⁻ X, F X ∂circularGaussianRowArrayLaw R (Fin k) (1/2)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hFull] with X hX
    simp [F,hX]
  have hpre : MeasurableSet (schurFlagUnitaryColumns ⁻¹' sᶜ) :=
    hs.compl.preimage (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  rw [hz] at hh
  change 0 = ∫⁻ U, (schurFlagUnitaryColumns ⁻¹' sᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) U
    ∂complexUnitaryHaar R at hh
  rw [lintegral_indicator hpre,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hh
  exact ae_iff.mpr hh.symm

theorem ae_haarFlag_mem_schurFlagGaussianFrameRange :
    ∀ᵐ U ∂complexUnitaryHaar R, schurFlagUnitaryColumns U ∈ schurFlagGaussianFrameRange k m :=
  ae_haarFlag_of_ae_gaussianColumns measurableSet_schurFlagGaussianFrameRange
    schurFlagGaussianFrameRange_mul_iff (ae_gaussianColumns_mem_schurFlagGaussianFrameRange (by norm_num))

theorem ae_haarFlag_rowPivots_ne_zero (a : R → Fin k ↪ R) :
    ∀ᵐ U ∂complexUnitaryHaar R, ∀ r,
      (schurFlagRowPivotBlock a (schurFlagUnitaryColumns U) r).det ≠ 0 := by
  let s := {X : V | ∀ r, (schurFlagRowPivotBlock a X r).det ≠ 0}
  have hs : MeasurableSet s := by
    have he : s = ⋂ r : R, {X : V | (schurFlagRowPivotBlock a X r).det ≠ 0} := by
      ext X
      simp [s]
    rw [he]
    apply MeasurableSet.iInter
    intro r
    refine (measurableSet_eq_fun ?_ measurable_const).compl
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact continuous_id.matrix_elem (a r j) i
  have hFull : ∀ᵐ X ∂circularGaussianRowArrayLaw R (Fin k) (1/2), X ∈ s := by
    change ∀ᵐ X ∂circularGaussianRowArrayLaw R (Fin k) (1/2),
      ∀ r, (schurFlagRowPivotBlock a X r).det ≠ 0
    rw [ae_all_iff]
    intro r
    filter_upwards [ae_gaussianColumns_submatrix_det_ne_zero (by norm_num : (1/2 : ℝ≥0) ≠ 0) (a r)] with X hX
    change ((X.submatrix (a r) id)ᵀ).det ≠ 0
    rwa [Matrix.det_transpose]
  exact ae_haarFlag_of_ae_gaussianColumns hs
    (fun X T _ hT ↦ by
      change (∀ r, (schurFlagRowPivotBlock a (X*T) r).det ≠ 0) ↔ ∀ r, (schurFlagRowPivotBlock a X r).det ≠ 0
      simp only [schurFlagRowPivotBlock_mul,Matrix.det_mul,Matrix.det_transpose,mul_ne_zero_iff]
      exact ⟨fun h r ↦ (h r).2,fun h r ↦ ⟨hT,h r⟩⟩) hFull

end NHBandPoisson
