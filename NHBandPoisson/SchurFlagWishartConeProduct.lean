module

public import NHBandPoisson.SchurFlagHaarWishart
public import NHBandPoisson.ComplexWishartConeDensity

/-! The independent block Wishart laws in positive-cone coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

private theorem pi_withDensity_const_base {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    [SigmaFinite (μ.withDensity f)] :
    Measure.pi (fun _ : I ↦ μ.withDensity f) =
      (Measure.pi (fun _ : I ↦ μ)).withDensity (fun xs ↦ ∏ i, f (xs i)) := by
  let _ : MeasureSpace X := { toMeasurableSpace := inferInstance, volume := μ }
  exact pi_eq_withDensity_prod_of_sigmaFinite (fun _ : I ↦ f) (fun _ ↦ hf)
    (fun _ ↦ inferInstanceAs (SigmaFinite (μ.withDensity f)))

private theorem measurePreserving_hermitianMatrixOfCoordinates_complexWishart (k p : ℕ) :
    MeasurePreserving (hermitianMatrixOfCoordinates (n := k))
      ((hermitianConeMeasure k).withDensity (fun x ↦ complexWishartDensityConstant k p *
        complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x))) (complexWishartLaw (k+p) k) := by
  have hRead := complexWishartLaw_map_hermitianReadout_eq_coneDensity k p
  have hA : Measurable (hermitianMatrixOfCoordinates (n := k)) :=
    (continuous_hermitianMatrixOfCoordinates k).measurable
  refine ⟨hA,?_⟩
  rw [← hRead,Measure.map_map hA (continuous_hermitianMatrixReadout k).measurable]
  calc
    _ = (complexWishartLaw (k+p) k).map id := by
      apply Measure.map_congr
      filter_upwards [ae_complexWishartLaw_isHermitian (k+p) k] with A hA
      exact hermitianMatrixOfCoordinates_readout A hA
    _ = _ := Measure.map_id

theorem lintegral_complexWishart_field_eq_weighted_cone (L k p : ℕ)
    (f : (Fin L→Matrix (Fin k) (Fin k) ℂ)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ A, f A ∂Measure.pi (fun _ : Fin L ↦ complexWishartLaw (k+p) k)) =
      ∫⁻ xs : Fin L → HermitianMatrixCoordinates k,
        (∏ i, complexWishartDensityConstant k p *
          complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates (xs i))) *
        f (fun i ↦ hermitianMatrixOfCoordinates (xs i))
          ∂Measure.pi (fun _ : Fin L ↦ hermitianConeMeasure k) := by
  let X := HermitianMatrixCoordinates k
  let μ := hermitianConeMeasure k
  let w (x : X) := complexWishartDensityConstant k p *
    complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x)
  let g (xs : Fin L → X) := fun i ↦ hermitianMatrixOfCoordinates (xs i)
  have hw : Measurable w := measurable_const.mul ((measurable_complexWishartConeWeight k (k+p)).comp
    (continuous_hermitianMatrixOfCoordinates k).measurable)
  have h₁ : IsFiniteMeasure (μ.withDensity w) := by
    change IsFiniteMeasure ((hermitianConeMeasure k).withDensity (fun x ↦ complexWishartDensityConstant k p *
      complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x)))
    rw [← complexWishartLaw_map_hermitianReadout_eq_coneDensity]
    infer_instance
  let _ : IsFiniteMeasure (μ.withDensity w) := h₁
  have hP : MeasurePreserving g (Measure.pi (fun _ : Fin L ↦ μ.withDensity w))
      (Measure.pi (fun _ : Fin L ↦ complexWishartLaw (k+p) k)) :=
    measurePreserving_pi _ _ (fun _ ↦ measurePreserving_hermitianMatrixOfCoordinates_complexWishart k p)
  have hProd : Measurable (fun xs : Fin L → X ↦ ∏ i, w (xs i)) :=
    Finset.measurable_fun_prod _ (fun i _ ↦ hw.comp (measurable_pi_apply i))
  change (∫⁻ A, f A ∂Measure.pi (fun _ : Fin L ↦ complexWishartLaw (k+p) k)) =
    ∫⁻ xs : Fin L → X, (∏ i, w (xs i)) * f (g xs) ∂Measure.pi (fun _ : Fin L ↦ μ)
  rw [← hP.lintegral_comp hf,pi_withDensity_const_base μ w hw]
  have hfg : Measurable (fun xs ↦ f (g xs)) := hf.comp hP.measurable
  exact lintegral_withDensity_eq_lintegral_mul _ hProd hfg

theorem lintegral_schurFlagWishartCovarianceReciprocal_eq_weighted_cone (L k p : ℕ) :
    (∫⁻ A, schurFlagWishartCovarianceReciprocal (k+p) A
        ∂Measure.pi (fun _ : Fin L ↦ complexWishartLaw (k+p) k)) =
      ∫⁻ xs : Fin L → HermitianMatrixCoordinates k,
        (∏ i, complexWishartDensityConstant k p *
          complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates (xs i))) *
        schurFlagWishartCovarianceReciprocal (k+p) (fun i ↦ hermitianMatrixOfCoordinates (xs i))
          ∂Measure.pi (fun _ : Fin L ↦ hermitianConeMeasure k) := by
  exact lintegral_complexWishart_field_eq_weighted_cone L k p
    (schurFlagWishartCovarianceReciprocal (k+p)) (measurable_schurFlagWishartCovarianceReciprocal (k+p) L k)

end NHBandPoisson
