module

public import NHBandPoisson.JointPhaseGibbsMeasure
public import NHBandPoisson.JointBlockPhaseProfile
public import NHBandPoisson.DependentRowProduct
public import NHBandPoisson.JointProjectiveReference

/-! The block masses of independent reference Gaussian lines are
independent of their relative angles. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

private theorem measurePreserving_reorder_pairs {A B C D : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) (ρ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite κ] [SFinite ρ] :
    MeasurePreserving (fun p : (A × B) × (C × D) ↦ ((p.1.2,p.2.2),(p.1.1,p.2.1)))
      ((μ.prod ν).prod (κ.prod ρ)) ((ν.prod ρ).prod (μ.prod κ)) := by
  have h₁ := (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (Measure.measurePreserving_swap (μ:=κ) (ν:=ρ))
  have h₂ := measurePreserving_prodAssoc ν μ (ρ.prod κ)
  have h₃ := (MeasurePreserving.id ν).prod ((measurePreserving_prodAssoc μ ρ κ).symm MeasurableEquiv.prodAssoc)
  have h₄ := (MeasurePreserving.id ν).prod ((Measure.measurePreserving_swap (μ:=μ) (ν:=ρ)).prod (MeasurePreserving.id κ))
  have h₅ := (MeasurePreserving.id ν).prod (measurePreserving_prodAssoc ρ μ κ)
  have h₆ := (measurePreserving_prodAssoc ν ρ (μ.prod κ)).symm MeasurableEquiv.prodAssoc
  exact h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))

noncomputable def gaussianBlockPairRelativeAngle (W : ℕ) (l r : Fin (W+2) → ℂ) : ℂ :=
  ∑ i, normalizedGaussianDirection l i*normalizedGaussianDirection r i

theorem measurable_gaussianBlockPairRelativeAngle (W : ℕ) :
    Measurable (fun p : (Fin (W+2) → ℂ) × (Fin (W+2) → ℂ) ↦ gaussianBlockPairRelativeAngle W p.1 p.2) := by
  unfold gaussianBlockPairRelativeAngle
  apply Finset.measurable_sum
  intro i _
  exact (((measurable_pi_apply i).comp measurable_normalizedGaussianDirection).comp measurable_fst).mul
    (((measurable_pi_apply i).comp measurable_normalizedGaussianDirection).comp measurable_snd)

theorem kernelSphereLaw_map_bilinearAngle (W : ℕ) :
    let ν := kernelSphereLaw (Fin (W+2))
    (ν.prod ν).map (fun p ↦ ∑ i,p.1 i*p.2 i)=pathPhaseAngleLaw W := by
  intro ν
  let I := Fin (W+2)
  let F (p : (I → ℂ) × (I → ℂ)) := ∑ i,p.1 i*p.2 i
  have hF : Measurable F := Finset.measurable_sum _ (fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
  ext E hE
  let H : ℂ → ℝ≥0∞ := E.indicator 1
  have hH : Measurable H := measurable_const.indicator hE
  rw [← lintegral_indicator_one hE,lintegral_map hH hF]
  change (∫⁻ p,(H ∘ F) p ∂ν.prod ν)=_
  rw [lintegral_prod _ (hH.comp hF).aemeasurable]
  have h : ∀ᵐ l ∂ν, (∫⁻ r,H (F (l,r)) ∂ν)=∫⁻ w,kernelSphereFirstDensity W w*H w := by
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I:=I)] with l hl
    have hL : directionLengthSq (fun j ↦ conj (l j))=1 := (directionLengthSq_conj l).trans hl
    have h := lintegral_kernelSphere_inner_left W (fun j ↦ conj (l j)) hL hH
    simpa only [Complex.conj_conj,F] using h
  simp only [Function.comp_apply]
  rw [lintegral_congr_ae h,lintegral_const,measure_univ,mul_one,pathPhaseAngleLaw]
  change (∫⁻ w,(kernelSphereFirstDensity W * H) w)=_
  rw [← lintegral_withDensity_eq_lintegral_mul _ (measurable_kernelSphereFirstDensity W) hH]
  exact lintegral_indicator_one hE

theorem map_standardGaussianBlockPair_mass_angle (W : ℕ) :
    let ν := Measure.pi (fun _ : Fin (W+2) ↦ circularGaussian (1/2))
    let γ := gammaMeasure (W+2) 1
    (ν.prod ν).map (fun p ↦ ((directionLengthSq p.1,directionLengthSq p.2),
      gaussianBlockPairRelativeAngle W p.1 p.2))=(γ.prod γ).prod (pathPhaseAngleLaw W) := by
  intro ν γ
  let I := Fin (W+2)
  let polar (v : I → ℂ) := (normalizedGaussianDirection v,directionLengthSq v)
  let η := kernelSphereLaw I
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by positivity : 0<(W+2:ℝ)) zero_lt_one
  let F (p : ((I → ℂ) × ℝ) × ((I → ℂ) × ℝ)) := ((p.1.2,p.2.2), ∑ i,p.1.1 i*p.2.1 i)
  let q (p : ((I → ℂ) × ℝ) × ((I → ℂ) × ℝ)) := ((p.1.2,p.2.2),(p.1.1,p.2.1))
  let angle (p : (I → ℂ) × (I → ℂ)) := ∑ i,p.1 i*p.2 i
  have hp : Measurable polar := measurable_normalizedGaussianDirection.prodMk continuous_directionLengthSq.measurable
  have hPF : MeasurePreserving polar ν (η.prod γ) := by
    refine ⟨hp,?_⟩
    simpa only [show ((W+1:ℕ):ℝ)+1=(W+2:ℝ) by push_cast; ring] using map_standardGaussianDirection_mass (W+1)
  have hq : MeasurePreserving q ((η.prod γ).prod (η.prod γ)) ((γ.prod γ).prod (η.prod η)) :=
    measurePreserving_reorder_pairs η γ η γ
  have ha : Measurable angle := Finset.measurable_sum _ (fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
  have hAng : MeasurePreserving angle (η.prod η) (pathPhaseAngleLaw W) :=
    ⟨ha,kernelSphereLaw_map_bilinearAngle W⟩
  exact (((MeasurePreserving.id (γ.prod γ)).prod hAng).comp (hq.comp (hPF.prod hPF))).map_eq

noncomputable def pathPhaseNormalizedMassProfile (m : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  fun j ↦ m j/(∑ i,m i)

theorem measurable_pathPhaseNormalizedMassProfile : Measurable (pathPhaseNormalizedMassProfile (n:=n)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply i).div (Finset.measurable_sum _ (fun j _ ↦ measurable_pi_apply j))

theorem blockMass_normalizedGaussianDirection (v : BandVector W (n+1)) :
    blockMass (normalizedGaussianDirection v)=pathPhaseNormalizedMassProfile (blockMass v) := by
  funext j
  unfold normalizedGaussianDirection pathPhaseNormalizedMassProfile
  rw [blockMass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (directionLengthSq_nonneg _),← totalMass_eq_directionLengthSq,div_eq_mul_inv,mul_comm]
  rfl

theorem pathPhaseBlockDirection_normalizedGaussianDirection (v : BandVector W (n+1)) (hv : v≠0) (j : Fin (n+1)) :
    pathPhaseBlockDirection (normalizedGaussianDirection v) j=pathPhaseBlockDirection v j := by
  let a := (Real.sqrt (directionLengthSq v))⁻¹
  have hv' : 0<directionLengthSq v := lt_of_le_of_ne (directionLengthSq_nonneg _)
    (fun h ↦ hv ((directionLengthSq_eq_zero_iff v).mp h.symm))
  have ha : 0<a := inv_pos.mpr (Real.sqrt_pos.mpr hv')
  unfold pathPhaseBlockDirection
  change normalizedGaussianDirection ((a:ℂ) • (fun i ↦ v (j,i)))=_
  rw [normalizedGaussianDirection_smul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'),one_smul]

end NHBandPoisson
