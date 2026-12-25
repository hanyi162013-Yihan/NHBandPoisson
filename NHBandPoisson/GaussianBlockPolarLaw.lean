module

public import NHBandPoisson.RadialDirectionIndependence
public import NHBandPoisson.GaussianBlockMassLaw
public import NHBandPoisson.KernelSphereLaw

/-! For each Gaussian block, the squared mass and normalized complex
direction are independent. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

private theorem map_density_via_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {e : X → Y} (he : Measurable e)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ e)).map e=(μ.map e).withDensity w := by
  ext S hS
  rw [Measure.map_apply he hS,withDensity_apply _ (he hS),withDensity_apply _ hS,
    setLIntegral_map hS hw he]
  rfl

theorem standardGaussianPi_eq_radial (I : Type*) [Fintype I] :
    Measure.pi (fun _ : I ↦ circularGaussian (1/2)) =
      (volume : Measure (I → ℂ)).withDensity
        (fun v ↦ ENNReal.ofReal ((Real.pi⁻¹)^Fintype.card I*Real.exp (-directionLengthSq v))) := by
  have hσ : (1/2:ℝ≥0)≠0 := by norm_num
  have hFin (_ : I) : IsFiniteMeasure ((volume : Measure ℂ).withDensity (circularGaussianDensity (1/2))) := by
    rw [← circularGaussian_eq_withDensity hσ]
    infer_instance
  simp_rw [circularGaussian_eq_withDensity hσ]
  rw [pi_eq_withDensity_prod (fun _ : I ↦ circularGaussianDensity (1/2))
      (fun _ ↦ measurable_circularGaussianDensity _) hFin]
  congr 1
  funext v
  have hp : 0≤Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  simp_rw [circularGaussianDensity_half]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg hp (Real.exp_nonneg _)),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum,
    Finset.sum_neg_distrib,directionLengthSq]

set_option maxHeartbeats 1200000 in
theorem lintegral_standardGaussianDirection_mass_product [Nonempty I] {f : (I → ℂ) → ℝ≥0∞}
    {g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    let ν := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
    (∫⁻ v, f (normalizedGaussianDirection v)*g (directionLengthSq v) ∂ν)=
      (∫⁻ v, f (normalizedGaussianDirection v) ∂ν)*(∫⁻ v, g (directionLengthSq v) ∂ν) := by
  let E := EuclideanSpace ℂ I
  let e : (I → ℂ) ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℂ)).symm
  let μ := (volume : Measure (I → ℂ)).map e
  let ν := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
  let w (s : ℝ) := ENNReal.ofReal ((Real.pi⁻¹)^Fintype.card I*Real.exp (-s^2))
  let v := μ.withDensity (fun q : E ↦ w ‖q‖)
  let f' (q : E) := f (e.symm q)
  let g' (s : ℝ) := g (s^2)
  have hw : Measurable w := by unfold w; fun_prop
  have hf' : Measurable f' := hf.comp e.symm.continuous.measurable
  have hg' : Measurable g' := hg.comp (continuous_id.pow 2).measurable
  letI : IsAddHaarMeasure μ := e.isAddHaarMeasure_map volume
  letI : NullSingletonClass μ := by unfold μ; infer_instance
  have hN (x : I → ℂ) : ‖e x‖^2=directionLengthSq x := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hν : ν.map e=v := by
    have hEquiv : (fun x : I → ℂ ↦ ENNReal.ofReal
        ((Real.pi⁻¹)^Fintype.card I*Real.exp (-directionLengthSq x)))=
        (fun q : E ↦ w ‖q‖) ∘ e := by
      funext x
      simp only [Function.comp_apply,w,hN]
    unfold ν v μ
    rw [standardGaussianPi_eq_radial,hEquiv]
    exact map_density_via_measurable _ e.continuous.measurable (hw.comp continuous_norm.measurable)
  letI : IsProbabilityMeasure v := hν ▸
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  have hDir (x : I → ℂ) : e.symm (radialUnitDirection (e x))=normalizedGaussianDirection x := by
    rw [radialUnitDirection,map_smul,e.symm_apply_apply]
    have hs : Real.sqrt (directionLengthSq x)=‖e x‖ := by rw [← hN,Real.sqrt_sq (norm_nonneg _)]
    unfold normalizedGaussianDirection
    rw [hs]
    funext i
    rfl
  have hPull {H : E → ℝ≥0∞} (hH : Measurable H) :
      (∫⁻ q, H q ∂v)=∫⁻ x, H (e x) ∂ν := by rw [← hν,lintegral_map hH e.continuous.measurable]
  have h1 : Measurable (fun q : E ↦ f' (radialUnitDirection q)) := hf'.comp measurable_radialUnitDirection
  have h2 : Measurable (fun q : E ↦ g' ‖q‖) := hg'.comp continuous_norm.measurable
  have h := lintegral_radial_weightedDirection_norm_eq_mul μ hw hf' hg'
  change (∫⁻ q, f' (radialUnitDirection q)*g' ‖q‖ ∂v)=
    (∫⁻ q, f' (radialUnitDirection q) ∂v)*(∫⁻ q, g' ‖q‖ ∂v) at h
  have h12 : Measurable (fun q : E ↦ f' (radialUnitDirection q)*g' ‖q‖) := h1.mul h2
  rw [hPull h12,hPull h1,hPull h2] at h
  simpa only [f',g',hDir,hN] using h

theorem map_standardGaussianDirection_mass (k : ℕ) :
    (Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2))).map
      (fun v ↦ (normalizedGaussianDirection v,directionLengthSq v)) =
      (kernelSphereLaw (Fin (k+1))).prod (gammaMeasure (k+1) 1) := by
  let I := Fin (k+1)
  let ν := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
  let D := normalizedGaussianDirection (I:=I)
  let R := directionLengthSq (I:=I)
  have hD : Measurable D := measurable_normalizedGaussianDirection
  have hR : Measurable R := continuous_directionLengthSq.measurable
  change ν.map (fun v ↦ (D v,R v))=_
  rw [← standardGaussianBlockMass_map k]
  change ν.map (fun v ↦ (D v,R v))=(ν.map D).prod (ν.map R)
  apply (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hR.aemeasurable).mp
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S T hS hT
  let f : (I → ℂ) → ℝ≥0∞ := S.indicator 1
  let g : ℝ → ℝ≥0∞ := T.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  have hg : Measurable g := measurable_const.indicator hT
  have he (x : I → ℂ) : (D ⁻¹' S∩R ⁻¹' T).indicator (1:(I → ℂ) → ℝ≥0∞) x=f (D x)*g (R x) := by
    by_cases hx : D x∈S <;> by_cases hy : R x∈T <;> simp [f,g,hx,hy]
  calc
    _ = ∫⁻ x, (D ⁻¹' S∩R ⁻¹' T).indicator (1:(I → ℂ) → ℝ≥0∞) x ∂ν :=
      (lintegral_indicator_one ((hD hS).inter (hR hT))).symm
    _ = _ := by
      simp_rw [he]
      rw [lintegral_standardGaussianDirection_mass_product hf hg]
      change ((∫⁻ x, S.indicator (fun _ ↦ 1) (D x) ∂ν)*
        (∫⁻ x, T.indicator (fun _ ↦ 1) (R x) ∂ν))=_
      rw [lintegral_indicator_const_comp hD hS,lintegral_indicator_const_comp hR hT,one_mul,one_mul]

end NHBandPoisson
