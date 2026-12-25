module

public import NHBandPoisson.JointSpectralFibreLaw

/-! The affine coordinate weights are the chart laws of two independent
isotropic Gaussian lines. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators MeasureTheory ENNReal NNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def jointReferenceGaussian (n : ℕ) : Measure (Fin (n+1) → ℂ) :=
  Measure.pi (fun _ ↦ circularGaussian (1/2))

instance (n : ℕ) : IsProbabilityMeasure (jointReferenceGaussian n) := by
  unfold jointReferenceGaussian
  infer_instance

theorem map_jointGaussianProjectiveCoordinates :
    (jointReferenceGaussian n).map jointGaussianProjectiveCoordinates=
      volume.withDensity (fun x ↦ gaussianProjectiveChartConstant n*jointProjectiveVolumeWeight x) := by
  let c := gaussianProjectiveChartConstant n
  let d := jointProjectiveVolumeWeight (n:=n)
  let e := jointGaussianProjectiveCoordinates (n:=n)
  ext A hA
  let F : (Fin n → ℂ) → ℝ≥0∞ := A.indicator 1
  have hF : Measurable F := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA,lintegral_map hF measurable_jointGaussianProjectiveCoordinates]
  rw [jointReferenceGaussian,lintegral_jointGaussianProjectiveCoordinates hF]
  have hd : Measurable d := measurable_jointProjectiveVolumeWeight
  have hD : Measurable (fun x ↦ c*d x) := hd.const_mul _
  change c*(∫⁻ x,d x*F x)=_
  symm
  rw [← lintegral_indicator_one hA,lintegral_withDensity_eq_lintegral_mul _ hD hF]
  change (∫⁻ x,c*d x*F x)=_
  rw [lintegral_congr (fun x ↦ mul_assoc c (d x) (F x))]
  exact lintegral_const_mul _ (hd.mul hF)

theorem lintegral_jointProjectivePair {F : (Fin n → ℂ) × (Fin n → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F (jointGaussianProjectiveCoordinates p.1,jointGaussianProjectiveCoordinates p.2)
      ∂(jointReferenceGaussian n).prod (jointReferenceGaussian n))=
      (gaussianProjectiveChartConstant n)^2 *
        ∫⁻ p,jointProjectiveVolumeWeight p.1*jointProjectiveVolumeWeight p.2*F p := by
  let X := Fin (n+1) → ℂ
  let Y := Fin n → ℂ
  let μ := jointReferenceGaussian n
  let c := gaussianProjectiveChartConstant n
  let d := jointProjectiveVolumeWeight (n:=n)
  let e := jointGaussianProjectiveCoordinates (n:=n)
  let q := μ.map e
  have he : MeasurePreserving e μ q := ⟨measurable_jointGaussianProjectiveCoordinates,rfl⟩
  letI : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  have hμ : q=volume.withDensity (fun x ↦ c*d x) := map_jointGaussianProjectiveCoordinates
  have hd : Measurable d := measurable_jointProjectiveVolumeWeight
  have hd' : Measurable (fun x ↦ c*d x) := hd.const_mul _
  have hD : Measurable (fun p : Y × Y ↦ (c*d p.1)*(c*d p.2)) :=
    (hd'.comp measurable_fst).mul (hd'.comp measurable_snd)
  have hProduct : q.prod q=(volume:Measure (Y × Y)).withDensity (fun p ↦ (c*d p.1)*(c*d p.2)) := by
    rw [hμ,MeasureTheory.prod_withDensity hd' hd']
    rfl
  change (∫⁻ p : X × X,F (Prod.map e e p) ∂μ.prod μ)=c^2*_
  rw [(he.prod he).lintegral_comp hF,hProduct,lintegral_withDensity_eq_lintegral_mul _ hD hF]
  have h (p : Y × Y) : (c*d p.1)*(c*d p.2)*F p=c^2*(d p.1*d p.2*F p) := by
    rw [pow_two]
    ac_rfl
  change (∫⁻ p : Y × Y,(c*d p.1)*(c*d p.2)*F p)=_
  rw [lintegral_congr h]
  exact lintegral_const_mul _ (((hd.comp measurable_fst).mul (hd.comp measurable_snd)).mul hF)

theorem ae_jointReferenceGaussianPair_coords_ne_zero :
    ∀ᵐ p ∂(jointReferenceGaussian n).prod (jointReferenceGaussian n),
      (∀ j,p.1 j≠0) ∧ (∀ j,p.2 j≠0) := by
  let X := Fin (n+1) → ℂ
  have hX : MeasurableSet {v : X | ∀ j,v j≠0} := by
    have h : {v : X | ∀ j,v j≠0}=⋂ j : Fin (n+1),{v | v j≠0} := by ext v; simp
    rw [h]
    exact MeasurableSet.iInter (fun j ↦ (measurableSet_eq_fun (measurable_pi_apply j) measurable_const).compl)
  apply (Measure.ae_prod_iff_ae_ae ((measurable_fst hX).inter (measurable_snd hX))).mpr
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I:=Fin (n+1))] with l hl
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I:=Fin (n+1))] with r hr
  exact ⟨hl,hr⟩

end NHBandPoisson
