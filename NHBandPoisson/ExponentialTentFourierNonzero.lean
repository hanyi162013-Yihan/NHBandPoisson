module

public import NHBandPoisson.CircleMassCovarianceFourierSeries
public import NHBandPoisson.CompactExponentialDensityMaximum
public import NHBandPoisson.PoissonSwitchBridgeMidpoint

/-! Exponential tent profiles concentrate at the midpoint, so every
fixed nonconstant Fourier mode is present in some such profile. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ComplexConjugate

namespace NHBandPoisson

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3500000 in
theorem ringPeriodicPath_normalizedExponential_apply
    (f : C(unitInterval, ℝ)) (hf : f 1 = f 0) (a : ℝ) (u : UnitAddCircle) :
    ringPeriodicPath (unitIntervalNormalizedExponentialPath a f) u =
      Real.exp (a*ringPeriodicPath f u)/
        (∫ t : UnitAddCircle, Real.exp (a*ringPeriodicPath f t) ∂haarAddCircle) := by
  let g := unitIntervalNormalizedExponentialPath a f
  have hLoop : g 1 = g 0 := by
    simp only [g,unitIntervalNormalizedExponentialPath,ContinuousMap.smul_apply,exponentialPath_apply,hf]
  have hZ : (∫ t : UnitAddCircle, Real.exp (a*ringPeriodicPath f t) ∂haarAddCircle) =
      unitIntervalPathMean (exponentialPath a f) := by
    rw [unitIntervalPathMean_eq_integral]
    exact integral_comp_ringPeriodicPath_eq f hf (fun y ↦ Real.exp (a*y))
  let v : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 u
  have hv : (v:ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using v.property
  let t : unitInterval := ⟨v,⟨hv.1,hv.2.le⟩⟩
  have he : ((t:ℝ):UnitAddCircle) = u := AddCircle.coe_equivIco
  rw [hZ,← he,ringPeriodicPath_apply_coe_of_loop g hLoop t,ringPeriodicPath_apply_coe_of_loop f hf t]
  simp only [g,unitIntervalNormalizedExponentialPath,ContinuousMap.smul_apply,smul_eq_mul,
    exponentialPath_apply,div_eq_mul_inv,mul_comm]

theorem unitIntervalBridgeMidpointTent_one_eq_zero :
    unitIntervalBridgeMidpointTent 1 = unitIntervalBridgeMidpointTent 0 := by
  norm_num [unitIntervalBridgeMidpointTent_apply]

theorem unitIntervalBridgeMidpointTent_lt_midpoint {t : unitInterval}
    (ht : t ≠ unitIntervalBridgeMidpoint) :
    unitIntervalBridgeMidpointTent t < unitIntervalBridgeMidpointTent unitIntervalBridgeMidpoint := by
  rw [unitIntervalBridgeMidpointTent_apply,unitIntervalBridgeMidpointTent_apply,
    coe_unitIntervalBridgeMidpoint]
  have he : (t:ℝ) ≠ 1/2 := fun h ↦ ht (Subtype.ext (h.trans coe_unitIntervalBridgeMidpoint.symm))
  rcases lt_or_gt_of_ne he with h | h
  · rw [min_eq_left (by linarith : (t:ℝ) ≤ 1-(t:ℝ))]
    norm_num
    linarith
  · rw [min_eq_right (by linarith : 1-(t:ℝ) ≤ (t:ℝ))]
    norm_num
    linarith

theorem ringPeriodicPath_midpointTent_lt_midpoint {u : UnitAddCircle}
    (hu : u ≠ ((unitIntervalBridgeMidpoint:ℝ):UnitAddCircle)) :
    ringPeriodicPath unitIntervalBridgeMidpointTent u <
      ringPeriodicPath unitIntervalBridgeMidpointTent ((unitIntervalBridgeMidpoint:ℝ):UnitAddCircle) := by
  let v : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 u
  have hv : (v:ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using v.property
  let t : unitInterval := ⟨v,⟨hv.1,hv.2.le⟩⟩
  have he : ((t:ℝ):UnitAddCircle) = u := AddCircle.coe_equivIco
  rw [← he,ringPeriodicPath_apply_coe_of_loop _ unitIntervalBridgeMidpointTent_one_eq_zero t,
    ringPeriodicPath_apply_coe_of_loop _ unitIntervalBridgeMidpointTent_one_eq_zero unitIntervalBridgeMidpoint]
  exact unitIntervalBridgeMidpointTent_lt_midpoint (fun h ↦ hu (by rw [← he,h]))

theorem integral_fourier_eq_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ t : UnitAddCircle, fourier n t ∂haarAddCircle) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) (0:ℤ)
  rw [Pi.single_eq_of_ne (Ne.symm hn)] at h
  simpa only [fourierCoeff,neg_zero,fourier_zero,one_smul] using h

set_option maxHeartbeats 5000000 in
theorem exists_exponentialTent_nonzero_circleMassFourierCoordinate {j : ℤ} (hj : j ≠ 0) :
    ∃ n : ℕ, circleMassFourierCoordinate j
      (ringPeriodicPath (unitIntervalNormalizedExponentialPath (n:ℝ) unitIntervalBridgeMidpointTent)) ≠ 0 := by
  let μ := (haarAddCircle (T := 1) : Measure UnitAddCircle)
  let S := ringPeriodicPath unitIntervalBridgeMidpointTent
  let u₀ := ((unitIntervalBridgeMidpoint:ℝ):UnitAddCircle)
  let P (n : ℕ) := compactExponentialDensityLaw μ S (n:ℝ)
  let F (n : ℕ) := ringPeriodicPath (unitIntervalNormalizedExponentialPath (n:ℝ) unitIntervalBridgeMidpointTent)
  let χ : C(UnitAddCircle, ℂ) := fourier (-j)
  let w := conj (χ u₀)
  let g (u : UnitAddCircle) := (w*χ u).re
  have hg : Continuous g := Complex.continuous_re.comp (χ.continuous.const_mul w)
  let G : BoundedContinuousFunction UnitAddCircle ℝ := BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩
  have hG₀ : G u₀ = 1 := by
    change (conj (χ u₀)*χ u₀).re = 1
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm]
    rw [show ‖χ u₀‖ = 1 from Circle.norm_coe _]
    norm_num
  have hP : Tendsto P atTop (𝓝 (diracProba u₀)) :=
    tendsto_compactExponentialDensityLaw_dirac_of_unique_max μ S u₀
      (fun _ hu ↦ ringPeriodicPath_midpointTent_lt_midpoint hu)
  have hObs : Tendsto (fun n ↦ ∫ u, G u ∂(P n : Measure UnitAddCircle)) atTop (𝓝 1) := by
    have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).continuousAt.tendsto.comp hP
    change Tendsto (fun n ↦ ∫ u, G u ∂(P n : Measure UnitAddCircle)) atTop
      (𝓝 (∫ u, G u ∂Measure.dirac u₀)) at h
    rwa [integral_dirac,hG₀] at h
  obtain ⟨n,hn⟩ := (hObs.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  refine ⟨n,?_⟩
  let d := Real.exp ∘ fun u : UnitAddCircle ↦ (n:ℝ)*S u
  let Z := ∫ u, d u ∂μ
  have hd : Measurable d := (Real.continuous_exp.comp (S.continuous.const_mul _)).measurable
  have hFI (u : UnitAddCircle) : F n u = d u/Z :=
    ringPeriodicPath_normalizedExponential_apply _ unitIntervalBridgeMidpointTent_one_eq_zero (n:ℝ) u
  have hχI : Integrable χ μ := integrable_continuousMap_circle χ
  have hA : Integrable (fun u ↦ χ u*((F n u:ℝ):ℂ)) μ := by
    exact integrable_continuousMap_circle
      (χ*(⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp (F n))
  have hFourier : circleMassFourierCoordinate j (F n) =
      ∫ u, χ u*((F n u:ℝ):ℂ) ∂μ := by
    unfold circleMassFourierCoordinate fourierCoeff
    change (∫ u : UnitAddCircle, χ u*((F n u-1:ℝ):ℂ) ∂μ) = _
    simp_rw [Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]
    rw [integral_sub hA hχI,integral_fourier_eq_zero_of_ne_zero (neg_ne_zero.mpr hj),sub_zero]
  have hVal : (∫ u, G u ∂(P n : Measure UnitAddCircle)) = (w*circleMassFourierCoordinate j (F n)).re := by
    calc
      _ = (∫ u, d u*g u ∂μ)/Z :=
        integral_normalizedPositiveDensityLaw_eq_div μ hd (integrable_exp_continuousMap μ S (n:ℝ))
          (fun _ ↦ Real.exp_pos _) g
      _ = ∫ u, F n u*g u ∂μ := by
        rw [← integral_div]
        apply integral_congr_ae
        exact ae_of_all _ fun u ↦ by
          change d u*g u/Z = F n u*g u
          rw [hFI,div_mul_eq_mul_div]
      _ = _ := by
        have hRe : (∫ u, (w*(χ u*((F n u:ℝ):ℂ))).re ∂μ) =
            (∫ u, w*(χ u*((F n u:ℝ):ℂ)) ∂μ).re := integral_re (hA.const_mul w)
        rw [hFourier,← integral_const_mul,← hRe]
        apply integral_congr_ae
        apply ae_of_all
        intro u
        change F n u*(w*χ u).re = (w*(χ u*((F n u:ℝ):ℂ))).re
        rw [← mul_assoc,Complex.mul_re (w*χ u) ((F n u:ℝ):ℂ),
          Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  intro hZero
  change circleMassFourierCoordinate j (F n) = 0 at hZero
  rw [hZero,mul_zero] at hVal
  have hPos : (1:ℝ)/2 < ∫ u, G u ∂(P n : Measure UnitAddCircle) := hn
  rw [hVal,Complex.zero_re] at hPos
  norm_num at hPos

end NHBandPoisson
