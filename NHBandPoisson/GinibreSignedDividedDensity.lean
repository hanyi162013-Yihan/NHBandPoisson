module

public import NHBandPoisson.SchurFlagCoareaRegularity
public import NHBandPoisson.GinibreSoftGramChartError

/-! Absolute error bounds for signed conditional determinants control
the original finite divided density in the same normalization. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {k l W m : ℕ}
local notation "F" => Fin k
local notation "R" => F⊕Fin m
local notation "U" => ComplexUnitary R
local notation "T" => FlagLowerEntry k→ℂ

attribute [local irreducible] schurFlagHaarDetMoment schurFlagRingSchurCost schurFlagRowConstraintDensity

set_option maxHeartbeats 1800000 in
theorem schurFlagFiniteDividedDensity_eq_Haar_first_lintegral
    (d : R≃Site W (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<W) (hN : k+m=W*(l+1)) (z : F→ℂ) :
    let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
    let S := schurFlagReindexedRingSupport d
    schurFlagFiniteDividedDensity d p z=
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) k)*
        ∫⁻ u : U,(∫⁻ v : T,schurFlagHaarDividedWeight S p σ u z v) ∂complexUnitaryHaar R := by
  intro σ S
  let μ := complexUnitaryHaar R
  let K := ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*(k+m)))
  let f (p₀ : U×T) := schurFlagHaarDividedWeight S p σ p₀.1 z p₀.2
  let g (p₀ : U×T) :=
    ENNReal.ofReal (Real.exp (-(W:ℝ)*schurFlagRingSchurCost d (schurFlagUnitaryColumns p₀.1)
      (schurFlagUpperOfSpectral z p₀.2))/(∏ i, (schurFlagRingBlockCovariance d
        (schurFlagUnitaryColumns p₀.1) i).det.re^W))*
      schurFlagHaarDetMoment S p σ p₀.1 z p₀.2
  have hf : Measurable f := (measurable_schurFlagHaarDividedWeight S p σ).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hEq (v : T) : (∫⁻ u,f (u,v) ∂μ)=K*(∫⁻ u,g (u,v) ∂μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S p)] with u hu
    unfold f g schurFlagHaarDividedWeight
    rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d p hW _ _ hu,
      Nat.mul_comm (l+1) W,← hN,mul_div_assoc,
      ENNReal.ofReal_mul (by positivity : 0≤((W:ℝ)/Real.pi)^(k*(k+m))),mul_assoc]
  unfold schurFlagFiniteDividedDensity
  rw [ENNReal.ofReal_mul (by unfold schurFlagReferenceVolumeFactor; positivity),mul_assoc,← hN]
  congr 1
  rw [← lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
  have hChange : (∫⁻ v : T,K*(∫⁻ u,g (u,v) ∂μ))=(∫⁻ v : T,(∫⁻ u,f (u,v) ∂μ)) :=
    lintegral_congr fun v ↦ (hEq v).symm
  rw [hChange]
  exact (lintegral_prod_symm f hf.aemeasurable).symm.trans
    (lintegral_prod f hf.aemeasurable)

set_option maxHeartbeats 2500000 in
theorem enorm_schurFlagFiniteDividedDensity_sub_signed_le
    (d : R≃Site W (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<W) (hN : k+m=W*(l+1)) (z : F→ℂ)
    (hFin : schurFlagFiniteDividedDensity d p z≠⊤)
    (g : U×T→ℂ) (hg : Measurable g) :
    let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
    let S := schurFlagReindexedRingSupport d
    let c := schurFlagReferenceVolumeFactor (W*(l+1)) k
    let μ := (complexUnitaryHaar R).prod (volume:Measure T)
    let ρ (x : U×T) := schurFlagRowConstraintDensity S p σ
      (schurFlagUnitaryColumns x.1) (schurFlagUpperOfSpectral z x.2)
    let h (x : U×T) := schurFlagHaarDetMoment S p σ x.1 z x.2
    let E (x : U×T) := ρ x*‖((h x).toReal:ℂ)-g x‖ₑ
    (∫⁻ x,E x ∂μ)≠⊤ →
    Integrable (fun x ↦ ((ρ x).toReal:ℂ)*g x) μ ∧
    ‖((schurFlagFiniteDividedDensity d p z).toReal:ℂ)-
      (c:ℂ)*(∫ u,(∫ v,((ρ (u,v)).toReal:ℂ)*g (u,v)) ∂complexUnitaryHaar R)‖ₑ≤
      ENNReal.ofReal c*(∫⁻ x,E x ∂μ) := by
  intro σ S c μ ρ h E hE
  have hc : 0<c := by unfold c schurFlagReferenceVolumeFactor; positivity
  let f (x : U×T) := schurFlagHaarDividedWeight S p σ x.1 z x.2
  have hf : Measurable f := (measurable_schurFlagHaarDividedWeight S p σ).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hEq : schurFlagFiniteDividedDensity d p z=ENNReal.ofReal c*∫⁻ x,f x ∂μ :=
    (schurFlagFiniteDividedDensity_eq_Haar_first_lintegral d p hW hN z).trans
      (congrArg (ENNReal.ofReal c*·) (lintegral_prod f hf.aemeasurable).symm)
  have hTop : (∫⁻ x,f x ∂μ)≠⊤ := by
    intro ht
    rw [hEq,ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hFin
    exact hFin rfl
  have hI₀ : Integrable (fun x ↦ (f x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hTop
  let f₀ (x : U×T) : ℂ := (f x).toReal
  let g₀ (x : U×T) : ℂ := ((ρ x).toReal:ℂ)*g x
  have hf₀ : Integrable f₀ μ := Complex.ofRealCLM.integrable_comp hI₀
  have hg₀ : Measurable g₀ := by
    apply Measurable.mul _ hg
    apply Complex.measurable_ofReal.comp
    apply Measurable.ennreal_toReal
    unfold ρ
    exact (measurable_schurFlagRowConstraintDensity S p σ).comp
      (((continuous_subtype_val.matrix_submatrix id Sum.inl).measurable.comp measurable_fst).prodMk
        (continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hErr (x : U×T) : ‖f₀ x-g₀ x‖ₑ≤E x := by
    unfold f₀ g₀ f schurFlagHaarDividedWeight
    rw [ENNReal.toReal_mul,Complex.ofReal_mul]
    change ‖((ρ x).toReal:ℂ)*((h x).toReal:ℂ)-((ρ x).toReal:ℂ)*g x‖ₑ≤_
    rw [← mul_sub,enorm_mul]
    apply mul_le_mul' _ le_rfl
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases ht : ρ x=⊤
    · simp [ht]
    · rw [ENNReal.ofReal_toReal ht]
  have hDiff : Integrable (f₀-g₀) μ := by
    refine ⟨hf₀.aestronglyMeasurable.sub hg₀.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact (lintegral_mono hErr).trans_lt hE.lt_top
  have hIg : Integrable g₀ μ := by
    have hz := hf₀.sub hDiff
    rwa [sub_sub_cancel] at hz
  refine ⟨hIg,?_⟩
  have hMass : ((schurFlagFiniteDividedDensity d p z).toReal:ℂ)=c*(∫ x,f₀ x ∂μ) := by
    rw [hEq,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,Complex.ofReal_mul]
    have h := integral_toReal hf.aemeasurable (ae_lt_top hf hTop)
    simp only [f₀,integral_complex_ofReal,h]
  rw [hMass,← integral_prod g₀ hIg,← mul_sub,enorm_mul,← integral_sub hf₀ hIg]
  rw [← ofReal_norm (c:ℂ),Complex.norm_real,Real.norm_of_nonneg hc.le]
  exact mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hErr))

end NHBandPoisson
