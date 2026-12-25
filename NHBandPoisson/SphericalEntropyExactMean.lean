module

public import NHBandPoisson.GammaEntropyMoment
public import NHBandPoisson.SphericalEntropyLinearization

/-! The exact entropy deficit follows from independence of the
Gaussian radius and spherical direction. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal Topology

namespace NHBandPoisson

def sphericalEntropyDeficitMean (n : ℕ) : ℝ :=
  1 + Real.log (((n + 1 : ℕ) : ℝ)) - (harmonic (n + 1) : ℝ)

set_option maxHeartbeats 2000000 in
theorem integral_sphericalEntropyDeficit (n : ℕ) :
    (∫ u, sphericalEntropyDeficit u ∂sphericalCoordinateShareLaw (n + 1)) = sphericalEntropyDeficitMean n := by
  let I := Fin (n + 1)
  let w := ((n + 1 : ℕ) : ℝ)
  let μ := Measure.pi fun _ : I ↦ circularGaussian (1 / 2)
  let ν := gammaMeasure (n + 1) 1
  let D (v : I → ℂ) := normalizedGaussianDirection v
  let R (v : I → ℂ) := directionLengthSq v
  let U (v : I → ℂ) := squaredDirectionShares (D v)
  let A (v : I → ℂ) := R v / w
  let F (v : I → ℂ) := sphericalEntropyDeficit (U v)
  let B (v : I → ℂ) := exponentialMulLogAverage (squaredDirectionShares v)
  let G (v : I → ℂ) := A v * Real.log (A v)
  have hw : 0 < w := by dsimp [w]; positivity
  have hD : Measurable D := measurable_normalizedGaussianDirection
  have hR : Measurable R := continuous_directionLengthSq.measurable
  have hU : Measurable U := measurable_squaredDirectionShares.comp hD
  have hF : Measurable F := (continuous_sphericalEntropyDeficit _).measurable.comp hU
  have hA : Measurable A := hR.div_const _
  have hMass : MeasurePreserving R μ ν := ⟨hR, standardGaussianBlockMass_map n⟩
  have hDir : μ.map D = kernelSphereLaw I := rfl
  have hInd : IndepFun D R μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hR.aemeasurable).mpr
    rw [hDir, hMass.map_eq]
    exact map_standardGaussianDirection_mass n
  have hInd' : IndepFun F A μ := hInd.comp
    ((continuous_sphericalEntropyDeficit _).measurable.comp measurable_squaredDirectionShares)
    (measurable_id.div_const _)
  have hRad : ∀ᵐ v ∂μ, 0 < R v := by
    let j : I := 0
    filter_upwards [ae_circularGaussianPi_coordinate_ne_zero j (σ := 1 / 2) (by norm_num)] with v hv
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)).trans_le
      (Finset.single_le_sum (f := fun i : I ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hSplit : B =ᵐ[μ] fun v ↦ F v * A v + G v := by
    filter_upwards [hRad] with v hv
    let x := squaredDirectionShares v
    have hAvg : powerAverage 1 x = A v := by simp only [powerAverage, pow_one]; rfl
    have ha : 0 < A v := div_pos hv hw
    have hNorm : normalizeCoordinateWeights x = U v := by
      funext j
      exact (squaredDirectionShares_normalizedGaussianDirection v j).symm
    have h := sphericalEntropyDeficit_normalizeCoordinateWeights (Nat.succ_pos n) x
      (show 0 < powerAverage 1 x from hAvg.symm ▸ ha)
    rw [hNorm, hAvg] at h
    change B v = sphericalEntropyDeficit (U v) * A v + A v * Real.log (A v)
    rw [h, sub_mul, div_mul_cancel₀ _ ha.ne']
    ring
  have hMP (j : I) : MeasurePreserving (fun v : I → ℂ ↦ ‖v j‖ ^ 2) μ (expMeasure 1) := by
    have hc : MeasurePreserving (fun z : ℂ ↦ ‖z‖ ^ 2) (circularGaussian (1 / 2)) (expMeasure 1) :=
      ⟨(continuous_norm.pow 2).measurable, by simpa using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)⟩
    exact hc.comp (measurePreserving_eval (fun _ : I ↦ circularGaussian (1 / 2)) j)
  have hTerm (j : I) : Integrable (fun v : I → ℂ ↦ ‖v j‖ ^ 2 * Real.log (‖v j‖ ^ 2)) μ :=
    (hMP j).integrable_comp_of_integrable (memLp_unitExp_mul_log_two.integrable one_le_two)
  have hB : Integrable B μ := (integrable_finsetSum _ fun j _ ↦ hTerm j).div_const _
  have hG : Integrable G μ := hMass.integrable_comp_of_integrable (integrable_gammaNatShape_scaled_mul_log n)
  have hFA : Integrable (fun v ↦ F v * A v) μ := by
    refine (hB.sub hG).congr ?_
    filter_upwards [hSplit] with v hv
    exact sub_eq_of_eq_add hv
  have hSplitIntegral : (∫ v, B v ∂μ) = (∫ v, F v * A v ∂μ) + ∫ v, G v ∂μ :=
    (integral_congr_ae hSplit).trans (integral_add hFA hG)
  have hBMean : (∫ v, B v ∂μ) = sphericalEntropyDeficitLimit := by
    change (∫ v, (∑ j : I, ‖v j‖ ^ 2 * Real.log (‖v j‖ ^ 2)) / w ∂μ) = _
    rw [integral_div, integral_finsetSum _ (fun j _ ↦ hTerm j)]
    have hMean j : (∫ v, ‖v j‖ ^ 2 * Real.log (‖v j‖ ^ 2) ∂μ) = sphericalEntropyDeficitLimit := by
      have h := integral_map (hMP j).aemeasurable
        (f := fun x : ℝ ↦ x * Real.log x) Real.continuous_mul_log.aestronglyMeasurable
      rw [(hMP j).map_eq, integral_unitExp_mul_log] at h
      exact h.symm
    simp only [hMean, Finset.sum_const, Finset.card_univ, I, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hw.ne'
  have hFMean : (∫ v, F v ∂μ) =
      ∫ u, sphericalEntropyDeficit u ∂sphericalCoordinateShareLaw (n + 1) := by
    have hMap : μ.map U = sphericalCoordinateShareLaw (n + 1) := by
      change μ.map (squaredDirectionShares ∘ D) = (kernelSphereLaw I).map squaredDirectionShares
      rw [← Measure.map_map measurable_squaredDirectionShares hD, hDir]
    have h := integral_map (μ := μ) hU.aemeasurable (continuous_sphericalEntropyDeficit (n + 1)).aestronglyMeasurable
    rw [hMap] at h
    exact h.symm
  have hAMean : (∫ v, A v ∂μ) = 1 := by
    have h := integral_map hMass.aemeasurable (measurable_id.div_const w).aestronglyMeasurable
    change (∫ a : ℝ, a / w ∂μ.map R) = ∫ v, A v ∂μ at h
    rw [hMass.map_eq, integral_div] at h
    have hMean : (∫ a : ℝ, a ∂ν) = w := integral_gammaNatShape_id n
    rw [hMean, div_self hw.ne'] at h
    exact h.symm
  have hGMean : (∫ v, G v ∂μ) =
      (harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant - Real.log w := by
    have h := integral_map hMass.aemeasurable (Real.continuous_mul_log.comp (continuous_id.div_const w)).aestronglyMeasurable
    change (∫ a : ℝ, (a / w) * Real.log (a / w) ∂μ.map R) = ∫ v, G v ∂μ at h
    rw [hMass.map_eq] at h
    exact h.symm.trans (integral_gammaNatShape_scaled_mul_log n)
  have hProd := hInd'.integral_fun_mul_eq_mul_integral hF.aestronglyMeasurable hA.aestronglyMeasurable
  rw [hBMean, hProd, hFMean, hAMean, mul_one, hGMean] at hSplitIntegral
  unfold sphericalEntropyDeficitLimit at hSplitIntegral
  unfold sphericalEntropyDeficitMean
  change _ = 1 + Real.log w - (harmonic (n + 1) : ℝ)
  linarith

end NHBandPoisson
