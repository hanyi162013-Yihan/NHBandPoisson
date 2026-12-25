module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficit
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficitTotalVariation

/-! The signed first correction is uniform in the deficit threshold. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def lowerTailDeficitTailCorrection (β t : ℝ) : ℝ :=
  if 0 ≤ t then -(β*t^2)*Real.exp (-β*t) else 0

private theorem measureReal_Ioi_eq_integral_of_realDensity (P : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ t, 0 ≤ f t)
    (hP : (P : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) (t : ℝ) :
    (P : Measure ℝ).real (Ioi t) = ∫ u in Ioi t, f u := by
  rw [hP,withDensity_real_apply_eq_integral hf.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) measurableSet_Ioi.nullMeasurableSet]
  exact integral_congr_ae (ae_of_all _ fun u ↦ ENNReal.toReal_ofReal (hn u))

set_option maxHeartbeats 4800000 in
theorem tendstoUniformly_scaled_probability_tails_of_densityCorrection
    (P : ℝ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (f : ℝ → ℝ → ℝ) (g D : ℝ → ℝ) (hD : Integrable D)
    (hQm : Measurable g) (hQn : ∀ t, 0 ≤ g t)
    (hQ : (Q : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)))
    (hP : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), Measurable (f x) ∧ (∀ t, 0 ≤ f x t) ∧
      (P x : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (f x t)))
    (hL1 : Tendsto (fun x : ℝ ↦ ∫ t : ℝ, |(f x t-g t)/x-D t|) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    TendstoUniformly (fun x t : ℝ ↦
      ((P x : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t))/x)
      (fun t : ℝ ↦ ∫ u in Ioi t, D u) (𝓝[>] (0:ℝ)) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hSmall := hL1.eventually (Iio_mem_nhds hε)
  have hgI := integrable_of_measure_eq_withDensity_real hQm hQn hQ
  filter_upwards [hSmall,hP] with x hx hP t
  obtain ⟨hfm,hfn,hPx⟩ := hP
  have hfI := integrable_of_measure_eq_withDensity_real hfm hfn hPx
  let S (u : ℝ) := (f x u-g u)/x
  have hS : Integrable S := (hfI.sub hgI).div_const x
  have hSD : Integrable (fun u ↦ S u-D u) := hS.sub hD
  have he : ((P x : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t))/x =
      ∫ u in Ioi t, S u := by
    rw [measureReal_Ioi_eq_integral_of_realDensity (P x) hfm hfn hPx,
      measureReal_Ioi_eq_integral_of_realDensity Q hQm hQn hQ,
      ← integral_sub hfI.integrableOn hgI.integrableOn,← integral_div]
  rw [Real.dist_eq,abs_sub_comm,he,← integral_sub hS.integrableOn hD.integrableOn]
  refine (abs_integral_le_integral_abs).trans_lt ?_
  have hBound : (∫ u in Ioi t, |S u-D u|) ≤ ∫ u, |S u-D u| :=
    setIntegral_le_integral hSD.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  exact hBound.trans_lt hx

set_option maxHeartbeats 5200000 in
theorem tendstoUniformly_lowerTailDeficitLaw_firstCorrection_of_densityLimit
    (μ : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : Measurable f) (hfn : ∀ t, 0 ≤ f t)
    (hPos : ∀ x > 0, 0 < (μ : Measure ℝ).real (Iic x))
    (hDensity : PlanarPoissonSample.SwitchBridgeEnergySmallDeficitDensityLimit μ f β hβ)
    (hTail : ∀ t ≥ (0:ℝ), Tendsto (fun x : ℝ ↦
        ((lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t)-Real.exp (-β*t))/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(β*t^2)*Real.exp (-β*t)))) :
    TendstoUniformly (fun x t : ℝ ↦ ((lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t)-
        (exponentialLowerTailDeficitLimitLaw β hβ : Measure ℝ).real (Ioi t))/x)
      (lowerTailDeficitTailCorrection β) (𝓝[>] (0:ℝ)) := by
  let P := lowerTailDeficitLaw μ
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  let F (x : ℝ) := (μ : Measure ℝ).real (Iic x)
  let d (x : ℝ) := lowerTailDeficitDensity f (F x) x
  let g := exponentialPDFReal β
  let D := lowerTailDeficitDensityCorrection β
  let S (x t : ℝ) := ((P x : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t))/x
  let J := lowerTailDeficitTailCorrection β
  have hX : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hD : Integrable D := integrable_lowerTailDeficitDensityCorrection hβ
  have hQ : (Q : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := rfl
  have hP : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), Measurable (d x) ∧ (∀ t, 0 ≤ d x t) ∧
      (P x : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (d x t)) := by
    filter_upwards [hX] with x hx
    refine ⟨measurable_lowerTailDeficitDensity hf _ _,?_,hDensity.1 x hx⟩
    intro t
    unfold d lowerTailDeficitDensity
    split
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hfn _)) (hPos x hx).le
    · exact le_rfl
  have hU : TendstoUniformly S (fun t : ℝ ↦ ∫ u in Ioi t, D u) (𝓝[>] (0:ℝ)) :=
    tendstoUniformly_scaled_probability_tails_of_densityCorrection P Q d g D hD
      (measurable_exponentialPDFReal β) (exponentialPDFReal_nonneg hβ) hQ hP hDensity.2.1
  have hPoint (t : ℝ) : Tendsto (fun x : ℝ ↦ S x t) (𝓝[>] 0) (𝓝 (J t)) := by
    by_cases ht : 0 ≤ t
    · have he : (Q : Measure ℝ).real (Ioi t) = Real.exp (-β*t) := by
        rw [measureReal_exponentialLowerTailDeficitLimitLaw_Ioi hβ,ite_eq_left ht]
      simpa only [S,J,lowerTailDeficitTailCorrection,ite_eq_left ht,he] using hTail t ht
    · rw [show J t = 0 by unfold J lowerTailDeficitTailCorrection; rw [ite_eq_right ht]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hX] with x hx
      unfold S P Q
      rw [measureReal_lowerTailDeficitLaw_Ioi_eq_Iio_ratio μ hx (hPos x hx) t,
        measureReal_exponentialLowerTailDeficitLimitLaw_Ioi hβ,ite_eq_right ht,ite_eq_right ht,sub_self,zero_div]
  have he : (fun t : ℝ ↦ ∫ u in Ioi t, D u) = J :=
    funext fun t ↦ tendsto_nhds_unique (hU.tendsto_at t) (hPoint t)
  rwa [he] at hU

namespace PlanarPoissonSample

theorem poissonSwitchBridgeEnergyRawLaw_smallDeficit_uniformTailProfile :
    let β := poissonSwitchVarianceRate/8
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    TendstoUniformly (fun x t : ℝ ↦
      ((lowerTailDeficitLaw poissonSwitchBridgeEnergyRawLaw x : Measure ℝ).real (Ioi t)-
        (exponentialLowerTailDeficitLimitLaw β hβ : Measure ℝ).real (Ioi t))/x)
      (lowerTailDeficitTailCorrection β) (𝓝[>] (0:ℝ)) := by
  intro β hβ
  obtain ⟨hf,hfn,_,_⟩ := poissonSwitchBridgeEnergyRawDensity_properties
  exact tendstoUniformly_lowerTailDeficitLaw_firstCorrection_of_densityLimit
    _ hβ hf.measurable hfn (fun _ hx ↦ measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_pos hx)
    poissonSwitchBridgeEnergyRawLaw_smallDeficit_densityLimit
    poissonSwitchBridgeEnergyRawLaw_smallDeficit_limit.2

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_uniformTailProfile :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    TendstoUniformly (fun x t : ℝ ↦
      ((lowerTailDeficitLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw x : Measure ℝ).real (Ioi t)-
        (exponentialLowerTailDeficitLimitLaw β hβ : Measure ℝ).real (Ioi t))/x)
      (lowerTailDeficitTailCorrection β) (𝓝[>] (0:ℝ)) := by
  intro β hβ
  obtain ⟨hf,hfn,_,_⟩ := poissonCountNormalizedSwitchBridgeEnergyDensity_properties
  exact tendstoUniformly_lowerTailDeficitLaw_firstCorrection_of_densityLimit
    _ hβ hf.measurable hfn (fun _ hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_densityLimit
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_limit.2

end PlanarPoissonSample

end NHBandPoisson
