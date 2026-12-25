module

public import NHBandPoisson.EntropyRadialResidual
public import NHBandPoisson.UnitExponentialScoreSecondMoment
public import NHBandPoisson.RealWeakSecondMomentCoupling

/-! The exactly centered entropy fluctuation is orthogonal to its
radial correction. Its second moment therefore converges to the
variance of the exponential score. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

def exponentialEntropyScoreVariance : ℝ := variance exponentialEntropyScore (expMeasure 1)

set_option maxHeartbeats 1700000 in
theorem exponentialEntropyScoreVariance_eq_sphericalSecondMoment (n : ℕ) :
    let w := (((n + 1 : ℕ) : ℝ))
    exponentialEntropyScoreVariance =
      (1 + w⁻¹) * (∫ u, centeredSphericalEntropyFluctuation n u ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) +
        ∫ a, entropyRadialResidual n a ^ 2 ∂scaledGammaMassLaw n := by
  intro w
  let I := Fin (n + 1)
  let μ := unitExpSample (n + 1)
  let U (x : I → ℝ) := normalizeCoordinateWeights x
  let A (x : I → ℝ) := powerAverage 1 x
  let F := unitExpScoreLinearFluctuation exponentialEntropyScore (n + 1)
  let G (x : I → ℝ) := centeredSphericalEntropyFluctuation n (U x)
  let R (x : I → ℝ) := entropyRadialResidual n (A x)
  have hU : Measurable U := measurable_normalizeCoordinateWeights _
  have hA : Measurable A := measurable_powerAverage _ _
  have hUMP : MeasurePreserving U μ (sphericalCoordinateShareLaw (n + 1)) :=
    ⟨hU, (sphericalCoordinateShareLaw_eq_map_unitExpSample (n + 1)).symm⟩
  have hAMP : MeasurePreserving A μ (scaledGammaMassLaw n) := ⟨hA, map_unitExpSample_mean n⟩
  have hUpull {f : (I → ℝ) → ℝ} (hf : Measurable f) :
      (∫ x, f (U x) ∂μ) = ∫ u, f u ∂sphericalCoordinateShareLaw (n + 1) := by
    rw [← hUMP.map_eq, integral_map hU.aemeasurable hf.aestronglyMeasurable]
  have hApull {f : ℝ → ℝ} (hf : Measurable f) :
      (∫ x, f (A x) ∂μ) = ∫ a, f a ∂scaledGammaMassLaw n := by
    rw [← hAMP.map_eq, integral_map hA.aemeasurable hf.aestronglyMeasurable]
  have hG : Measurable G := (continuous_centeredSphericalEntropyFluctuation n).measurable.comp hU
  have hPos : ∀ᵐ x ∂μ, 0 < A x := hAMP.quasiMeasurePreserving.ae (ae_scaledGammaMassLaw_pos n)
  have hFEq : F =ᵐ[μ] fun x ↦ G x * A x + R x := by
    filter_upwards [hPos] with x hx
    change 0 < A x at hx
    have h := sphericalEntropyFluctuation_of_exponential (Nat.succ_pos n) x hx
    let d := sphericalEntropyDeficit (U x)
    change Real.sqrt w * (d - sphericalEntropyDeficitLimit) =
      F x / A x + Real.sqrt w * ((A x - 1) / A x - Real.log (A x)) at h
    change F x = Real.sqrt w * (d - sphericalEntropyDeficitMean n) * A x +
      Real.sqrt w * (A x * Real.log (A x) - A x + 1 +
        A x * (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit))
    field_simp [hx.ne'] at h
    linear_combination -h
  have hFLp : MemLp F 2 μ :=
    memLp_unitExpScoreLinearFluctuation_two _ _ memLp_exponentialEntropyScore_two
  have hRLp : MemLp R 2 μ := (memLp_entropyRadialResidual_two n).comp_measurePreserving hAMP
  have hRes : (fun x ↦ F x - R x) =ᵐ[μ] fun x ↦ G x * A x := by
    filter_upwards [hFEq] with x hx
    exact sub_eq_of_eq_add hx
  have hGLp : MemLp (fun x ↦ G x * A x) 2 μ := (memLp_congr_ae hRes).mp (hFLp.sub hRLp)
  have hGInt : Integrable (fun x ↦ (G x * A x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hGLp.aestronglyMeasurable).mp hGLp
  have hRInt : Integrable (fun x ↦ R x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hRLp.aestronglyMeasurable).mp hRLp
  have hCross : Integrable (fun x ↦ G x * A x * R x) μ := hGLp.integrable_mul hRLp
  have hInd : IndepFun G A μ := (indepFun_unitExpSample_normalize_and_mean n).comp
    (continuous_centeredSphericalEntropyFluctuation n).measurable measurable_id
  let sq (x : ℝ) := x ^ 2
  have hSq : Measurable sq := measurable_id.pow_const 2
  have hGSq : (∫ x, (G x * A x) ^ 2 ∂μ) =
      (∫ x, G x ^ 2 ∂μ) * ∫ x, A x ^ 2 ∂μ := by
    simp_rw [mul_pow]
    exact (hInd.comp hSq hSq).integral_fun_mul_eq_mul_integral
      (hSq.comp hG).aestronglyMeasurable (hSq.comp hA).aestronglyMeasurable
  have hGMean : (∫ x, G x ∂μ) = 0 := by
    rw [hUpull (continuous_centeredSphericalEntropyFluctuation n).measurable,
      integral_centeredSphericalEntropyFluctuation]
  have hCrossZero : (∫ x, G x * A x * R x ∂μ) = 0 := by
    let b (a : ℝ) := a * entropyRadialResidual n a
    have hb : Measurable b := measurable_id.mul (continuous_entropyRadialResidual n).measurable
    simp_rw [mul_assoc]
    change (∫ x, G x * b (A x) ∂μ) = 0
    have h : (∫ x, G x * b (A x) ∂μ) = (∫ x, G x ∂μ) * ∫ x, b (A x) ∂μ :=
      (hInd.comp measurable_id hb).integral_fun_mul_eq_mul_integral
        hG.aestronglyMeasurable (hb.comp hA).aestronglyMeasurable
    rw [h, hGMean, zero_mul]
  have hFInt : (∫ x, F x ^ 2 ∂μ) = exponentialEntropyScoreVariance :=
    integral_unitExpScoreLinearFluctuation_sq _ (Nat.succ_pos n)
      memLp_exponentialEntropyScore_two integral_exponentialEntropyScore
  have hExpanded : (fun x ↦ F x ^ 2) =ᵐ[μ]
      fun x ↦ (G x * A x) ^ 2 + 2 * (G x * A x * R x) + R x ^ 2 := by
    filter_upwards [hFEq] with x hx
    rw [hx]
    ring
  have e₁ := integral_add hGInt (hCross.const_mul 2)
  have e₂ := integral_add (hGInt.add (hCross.const_mul 2)) hRInt
  simp only [Pi.add_apply] at e₁ e₂
  have hGpull : (∫ x, G x ^ 2 ∂μ) =
      ∫ u, centeredSphericalEntropyFluctuation n u ^ 2 ∂sphericalCoordinateShareLaw (n + 1) :=
    hUpull ((continuous_centeredSphericalEntropyFluctuation n).pow 2).measurable
  have hRpull : (∫ x, R x ^ 2 ∂μ) = ∫ a, entropyRadialResidual n a ^ 2 ∂scaledGammaMassLaw n :=
    hApull ((continuous_entropyRadialResidual n).pow 2).measurable
  have hASq : (∫ x, A x ^ 2 ∂μ) = 1 + w⁻¹ := (hApull hSq).trans (integral_scaledGammaMassLaw_sq n)
  rw [← hFInt, integral_congr_ae hExpanded, e₂, e₁, integral_const_mul, hCrossZero, mul_zero, add_zero, hGSq,
    hGpull, hRpull, hASq]
  ring

theorem memLp_id_centeredSphericalEntropyFluctuationLaw_two (n : ℕ) :
    MemLp (id : ℝ → ℝ) 2 (centeredSphericalEntropyFluctuationLaw n : Measure ℝ) := by
  have hMP : MeasurePreserving (centeredSphericalEntropyFluctuation n) (sphericalCoordinateShareLaw (n + 1))
      (centeredSphericalEntropyFluctuationLaw n : Measure ℝ) :=
    ⟨(continuous_centeredSphericalEntropyFluctuation n).measurable, rfl⟩
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hMP.aemeasurable).mpr
    (memLp_centeredSphericalEntropyFluctuation_two n)

theorem memLp_id_sphericalEntropyGaussianLaw_two :
    MemLp (id : ℝ → ℝ) 2 (sphericalEntropyGaussianLaw : Measure ℝ) :=
  memLp_id_gaussianReal 2

theorem integral_sq_sphericalEntropyGaussianLaw :
    (∫ x : ℝ, x ^ 2 ∂(sphericalEntropyGaussianLaw : Measure ℝ)) = exponentialEntropyScoreVariance := by
  have h := variance_eq_sub memLp_id_sphericalEntropyGaussianLaw_two
  let v := exponentialEntropyScoreVariance.toNNReal
  change variance id (gaussianReal 0 v) = (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) -
    (∫ x : ℝ, x ∂gaussianReal 0 v) ^ 2 at h
  rw [variance_id_gaussianReal, integral_id_gaussianReal, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
  exact h.symm.trans (Real.coe_toNNReal _ (variance_nonneg _ _))

theorem tendsto_integral_sq_centeredSphericalEntropyFluctuationLaw :
    Tendsto (fun n ↦ ∫ x : ℝ, x ^ 2 ∂(centeredSphericalEntropyFluctuationLaw n : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ, x ^ 2 ∂(sphericalEntropyGaussianLaw : Measure ℝ))) := by
  let w (n : ℕ) := (((n + 1 : ℕ) : ℝ))
  have hW : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hI : Tendsto (fun n ↦ (w n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hW
  let V := exponentialEntropyScoreVariance
  let R n := ∫ a, entropyRadialResidual n a ^ 2 ∂scaledGammaMassLaw n
  have hR : Tendsto R atTop (𝓝 0) := tendsto_integral_entropyRadialResidual_sq
  have h := (tendsto_const_nhds.sub hR : Tendsto (fun n ↦ V - R n) atTop (𝓝 (V - 0))).div
    (tendsto_const_nhds.add hI : Tendsto (fun n ↦ 1 + (w n)⁻¹) atTop (𝓝 (1 + 0))) (by norm_num)
  rw [sub_zero, add_zero, div_one] at h
  rw [integral_sq_sphericalEntropyGaussianLaw]
  apply h.congr
  intro n
  change (V - R n) / (1 + (w n)⁻¹) =
    ∫ x : ℝ, x ^ 2 ∂(sphericalCoordinateShareLaw (n + 1)).map (centeredSphericalEntropyFluctuation n)
  have hs : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  rw [integral_map (continuous_centeredSphericalEntropyFluctuation n).measurable.aemeasurable hs.aestronglyMeasurable]
  have hV := exponentialEntropyScoreVariance_eq_sphericalSecondMoment n
  change V = (1 + (w n)⁻¹) * _ + R n at hV
  rw [hV, add_sub_cancel_right, mul_comm, mul_div_cancel_right₀]
  have hw : 0 < w n := by dsimp [w]; positivity
  positivity

theorem exists_centeredSphericalEntropy_meanSquareCoupling :
    ∃ C : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, (C n).map Prod.fst = centeredSphericalEntropyFluctuationLaw n) ∧
      (∀ n, (C n).map Prod.snd = sphericalEntropyGaussianLaw) ∧
      Tendsto (fun n ↦ ∫ x : ℝ × ℝ, (x.1 - x.2) ^ 2 ∂(C n : Measure (ℝ × ℝ))) atTop (𝓝 0) :=
  exists_realLaw_meanSquareCoupling_of_weak centeredSphericalEntropyFluctuationLaw sphericalEntropyGaussianLaw
    tendsto_centeredSphericalEntropyFluctuationLaw memLp_id_centeredSphericalEntropyFluctuationLaw_two
    memLp_id_sphericalEntropyGaussianLaw_two tendsto_integral_sq_centeredSphericalEntropyFluctuationLaw

end NHBandPoisson
