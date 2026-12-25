module

public import NHBandPoisson.ConditionalLowerTailDeficitTotalVariation
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTail
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailDensityAsymptotics
public import NHBandPoisson.RealDensityDerivativeSupport

/-! Sharp total-variation convergence of the conditional deficit
for each normalization of the switch-bridge energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyRawDensity_properties :
    let P := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
    let f := realDensityDerivativeValue P 0
    Continuous f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t ≤ 0, f t = 0) ∧
      P = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) := by
  intro P f
  obtain ⟨D,_⟩ := exists_poissonSwitchBridgeEnergy_density_derivativeChains 0
  change RealDensityDerivativeChain P 0 at D
  have he : f = D.value 0 := realDensityDerivativeValue_eq_of_chain D le_rfl
  rw [he]
  exact ⟨(D.bounds 0 le_rfl).continuous,D.nonneg,
    fun _ ht ↦ D.value_eq_zero_of_nonpos ae_poissonSwitchBridgeEnergyRawLaw_nonneg le_rfl ht,
    D.measure_eq_withDensity⟩

theorem poissonCountNormalizedSwitchBridgeEnergyDensity_properties :
    let P := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    let f := poissonCountNormalizedSwitchBridgeEnergyDensity
    Continuous f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t ≤ 0, f t = 0) ∧
      P = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) := by
  intro P f
  let s := 4/Real.pi
  let g := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨hg,hgN,hg₀,hRaw⟩ := poissonSwitchBridgeEnergyRawDensity_properties
  have he (t : ℝ) : f t = s*g (s*t) :=
    poissonCountNormalizedSwitchBridgeEnergyDensity_eq_rescaled_raw t
  have hfun : f = fun t ↦ s*g (s*t) := funext he
  refine ⟨?_,?_,?_,?_⟩
  · rw [hfun]
    exact (hg.comp (continuous_id.const_mul s)).const_mul s
  · intro t
    rw [he]
    exact mul_nonneg hs.le (hgN _)
  · intro t ht
    have hz : g (s*t) = 0 := hg₀ _ (mul_nonpos_of_nonneg_of_nonpos hs.le ht)
    rw [he,hz,mul_zero]
  · change (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ) = _
    have hm := map_withDensity_real_affine _ hg.measurable.ennreal_ofReal (inv_ne_zero hs.ne') 0
    simp only [add_zero,inv_inv,abs_of_pos hs,sub_zero,div_inv_eq_mul] at hm
    rw [toMeasure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_map_raw,hRaw,hm]
    congr 1
    funext t
    rw [← ENNReal.ofReal_mul hs.le,he,mul_comm t s]

/-- Exact cutoff density, its signed first correction in L¹, and
the sharp total-variation error against the limiting exponential law. -/
def SwitchBridgeEnergySmallDeficitDensityLimit (μ : ProbabilityMeasure ℝ)
    (f : ℝ → ℝ) (β : ℝ) (hβ : 0 < β) : Prop :=
  let F (x : ℝ) := (μ : Measure ℝ).real (Iic x)
  let d (x : ℝ) := lowerTailDeficitDensity f (F x) x
  (∀ x > 0, (lowerTailDeficitLaw μ x : Measure ℝ) =
    volume.withDensity (fun t ↦ ENNReal.ofReal (d x t))) ∧
  Tendsto (fun x : ℝ ↦ ∫ t : ℝ,
      |(d x t-exponentialPDFReal β t)/x-lowerTailDeficitDensityCorrection β t|)
    (𝓝[>] (0:ℝ)) (𝓝 0) ∧
  Tendsto (fun x : ℝ ↦
      tvDist (lowerTailDeficitLaw μ x : Measure ℝ) (exponentialLowerTailDeficitLimitLaw β hβ)/x)
    (𝓝[>] (0:ℝ)) (𝓝 ((8/β)*Real.exp (-2)))

private theorem switchBridgeEnergySmallDeficitDensityLimit_of_asymptotics
    (μ : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hf : Continuous f) (hfn : ∀ t, 0 ≤ f t) (hf₀ : ∀ t ≤ 0, f t = 0)
    (hμ : (μ : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (hPos : ∀ x > 0, 0 < (μ : Measure ℝ).real (Iic x))
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(μ : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(μ : Measure ℝ).real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ))
    (hDensitySlope : Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*f x-β*C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (β*κ))) :
    SwitchBridgeEnergySmallDeficitDensityLimit μ f β hβ := by
  refine ⟨fun x hx ↦ lowerTailDeficitLaw_eq_withDensity μ hf.measurable hμ hx (hPos x hx),?_,?_⟩
  · exact (tendsto_integral_lowerTailDeficitDensity_firstCorrection
      hβ hC hf.measurable hf₀ hTail hSlope hDensitySlope).1
  · exact tendsto_tvDist_lowerTailDeficitLaw_exponential_div
      μ hβ hC hf.measurable hfn hf₀ hμ hPos hTail hSlope hDensitySlope

theorem poissonSwitchBridgeEnergyRawLaw_smallDeficit_densityLimit :
    let β := poissonSwitchVarianceRate/8
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    let f := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
    SwitchBridgeEnergySmallDeficitDensityLimit poissonSwitchBridgeEnergyRawLaw f β hβ := by
  intro β hβ f
  obtain ⟨hf,hfn,hf₀,hμ⟩ := poissonSwitchBridgeEnergyRawDensity_properties
  apply switchBridgeEnergySmallDeficitDensityLimit_of_asymptotics _
    hβ (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi) hf hfn hf₀ hμ
    (fun _ hx ↦ measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_pos hx)
  · simpa only [β,div_div] using tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  · exact tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection
  · have h := tendsto_poissonSwitchBridgeEnergyRawDensity_smallTail_firstCorrection
    change Tendsto (fun x : ℝ ↦
      (x^2*Real.exp (β/x)*f x-β*(2*Real.sqrt 2/Real.sqrt Real.pi))/x)
      (𝓝[>] 0) (𝓝 (-(3/16)*(2*Real.sqrt 2/Real.sqrt Real.pi))) at h
    rwa [show -(3/16)*(2*Real.sqrt 2/Real.sqrt Real.pi) =
      β*(-(3/(16*β))*(2*Real.sqrt 2/Real.sqrt Real.pi)) by field_simp [hβ.ne']] at h

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_densityLimit :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    SwitchBridgeEnergySmallDeficitDensityLimit poissonCountNormalizedSwitchBridgeEnergyLimitLaw
      poissonCountNormalizedSwitchBridgeEnergyDensity β hβ := by
  intro β hβ
  obtain ⟨hf,hfn,hf₀,hμ⟩ := poissonCountNormalizedSwitchBridgeEnergyDensity_properties
  apply switchBridgeEnergySmallDeficitDensityLimit_of_asymptotics _
    hβ (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi) hf hfn hf₀ hμ
    (fun _ hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
  · simpa only [β,div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  · exact tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection
  · have h := tendsto_poissonCountNormalizedSwitchBridgeEnergyDensity_smallTail_firstCorrection
    change Tendsto (fun x : ℝ ↦
      (x^2*Real.exp (β/x)*poissonCountNormalizedSwitchBridgeEnergyDensity x-
        β*(2*Real.sqrt 2/Real.sqrt Real.pi))/x)
      (𝓝[>] 0) (𝓝 (-(3/16)*(2*Real.sqrt 2/Real.sqrt Real.pi))) at h
    rwa [show -(3/16)*(2*Real.sqrt 2/Real.sqrt Real.pi) =
      β*(-(3/(16*β))*(2*Real.sqrt 2/Real.sqrt Real.pi)) by field_simp [hβ.ne']] at h

end NHBandPoisson.PlanarPoissonSample
