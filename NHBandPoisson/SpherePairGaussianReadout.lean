module

public import NHBandPoisson.UnitaryHaarPairSphereReadout
public import NHBandPoisson.UnitExponentialAverageConcentration
public import NHBandPoisson.GaussianRadial

/-! A pair of spherical projection shares is a pair of Gaussian
squares divided by the common Gaussian vector norm. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped ComplexConjugate NNReal Topology

namespace NHBandPoisson

def gaussianPairSquaredOverlapProjection (r : ℝ) : ℂ × ℂ → ℝ × ℝ :=
  gaussianPairSquaredProjection (Real.sqrt r : ℂ) (Real.sqrt (1 - r))

theorem continuous_gaussianPairSquaredOverlapProjection (r : ℝ) :
    Continuous (gaussianPairSquaredOverlapProjection r) := continuous_gaussianPairSquaredProjection _ _

theorem continuous_gaussianPairSquaredOverlapProjection_parameter (z : ℂ × ℂ) :
    Continuous (fun r ↦ gaussianPairSquaredOverlapProjection r z) := by
  unfold gaussianPairSquaredOverlapProjection gaussianPairSquaredProjection gaussianPairProjection
  fun_prop

set_option maxHeartbeats 1600000 in
theorem map_circularGaussian_pi_squaredProjectionSharePair (n : ℕ) (σ : ℝ≥0)
    {a : Fin (n + 2) → ℂ} (ha : directionLengthSq a = 1) :
    (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)).map (sphereCoordinateProjectionSharePair a) =
      (circularGaussianPair σ).map (gaussianPairSquaredOverlapProjection (‖a 0‖ ^ 2)) := by
  let μ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)
  let S (z : ℂ × ℂ) := (‖z.1‖ ^ 2, ‖z.2‖ ^ 2)
  let P (z : Fin (n + 2) → ℂ) := (z 0, ∑ j, conj (a j) * z j)
  have hP : Measurable P := (measurable_pi_apply 0).prodMk
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  have hS : Measurable S := (measurable_fst.norm.pow_const 2).prodMk (measurable_snd.norm.pow_const 2)
  have hT : directionLengthSq (a ∘ Fin.succ) = 1 - ‖a 0‖ ^ 2 := by
    unfold directionLengthSq at ha ⊢
    rw [Fin.sum_univ_succ] at ha
    simp only [Function.comp_apply]
    linarith
  change μ.map (S ∘ P) = _
  rw [← Measure.map_map hS hP, show μ.map P = _ from map_circularGaussian_pi_zeroAndProjection n σ a, hT,
    Measure.map_map hS (continuous_gaussianPairProjection _ _).measurable]
  change (circularGaussianPair σ).map (gaussianPairSquaredProjection (conj (a 0)) _) = _
  apply map_circularGaussianPair_squaredProjection_eq_of_norm_eq
  rw [Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg (a 0)),
    abs_of_nonneg (norm_nonneg (a 0))]

def gaussianDirectionAverage {W : ℕ} (z : Fin W → ℂ) : ℝ := directionLengthSq z / W

theorem measurable_gaussianDirectionAverage (W : ℕ) : Measurable (gaussianDirectionAverage (W := W)) :=
  continuous_directionLengthSq.measurable.div_const (W : ℝ)

theorem map_gaussianDirectionAverage_eq_unitExpAverage (W : ℕ) :
    (Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))).map gaussianDirectionAverage =
      (unitExpSample W).map (powerAverage 1) := by
  let μ := Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))
  let S (z : Fin W → ℂ) (i : Fin W) := ‖z i‖ ^ 2
  have hS : Measurable S := Measurable.of_eval fun i ↦ (measurable_pi_apply i).norm.pow_const 2
  have hM : μ.map S = unitExpSample W := by
    have hm : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
    let : ∀ _ : Fin W, IsProbabilityMeasure ((circularGaussian (1 / 2)).map (fun z : ℂ ↦ ‖z‖ ^ 2)) :=
      fun _ ↦ (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    change (Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))).map S = _
    rw [Measure.pi_map_pi (fun _ ↦ hm.aemeasurable)]
    congr 1
    funext i
    simpa using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)
  change μ.map (fun z ↦ (∑ i, ‖z i‖ ^ 2) / (W : ℝ)) = _
  rw [show (fun z : Fin W → ℂ ↦ (∑ i, ‖z i‖ ^ 2) / (W : ℝ)) = powerAverage 1 ∘ S by
    funext z
    simp [powerAverage, S]]
  rw [← Measure.map_map (measurable_powerAverage W 1) hS, hM]

theorem tendsto_real_gaussianDirectionAverage_far {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))).real
      {z | ε ≤ dist (gaussianDirectionAverage z) 1}) atTop (𝓝 0) := by
  have hBound := eventually_measureReal_unitExpSample_powerAverage_abs_ge_le_rpow (k := 1) (by omega) hε 1
  have hPower : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
    exact tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPower
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  filter_upwards [hBound] with W hW
  let A : Set ℝ := {x | ε ≤ dist x 1}
  have hA : MeasurableSet A := measurableSet_le measurable_const ((continuous_id.dist continuous_const).measurable)
  change (Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))).real (gaussianDirectionAverage ⁻¹' A) ≤ _
  rw [← map_measureReal_apply (measurable_gaussianDirectionAverage W) hA,
    map_gaussianDirectionAverage_eq_unitExpAverage, map_measureReal_apply (measurable_powerAverage W 1) hA]
  change (unitExpSample W).real {z | ε ≤ dist (powerAverage 1 z) 1} ≤ _
  simpa only [Real.dist_eq, Nat.factorial_one, Nat.cast_one] using hW

end NHBandPoisson
