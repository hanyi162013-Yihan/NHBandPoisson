module

public import NHBandPoisson.SphericalCoordinateShareMoments
public import NHBandPoisson.UnitExponentialAverageConcentration

/-! A normalized Gaussian block has site inverse participation
ratio close to twice its uniform value except with polynomially
small probability in the block width. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def normalizeCoordinateWeights {W : ℕ} (x : Fin W → ℝ) (i : Fin W) : ℝ :=
  x i / ∑ j : Fin W, x j

theorem measurable_normalizeCoordinateWeights (W : ℕ) : Measurable (normalizeCoordinateWeights (W := W)) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i).div
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

theorem map_standardGaussianSquaredCoordinates_unitExpSample (W : ℕ) :
    (Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))).map squaredDirectionShares = unitExpSample W := by
  change (Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))).map
    (fun x i ↦ ‖x i‖ ^ 2) = _
  have hNorm : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  rw [Measure.pi_map_pi (fun _ ↦ hNorm.aemeasurable), unitExpSample]
  congr 1
  funext i
  simpa using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)

theorem sphericalCoordinateShareLaw_eq_map_unitExpSample (W : ℕ) :
    sphericalCoordinateShareLaw W = (unitExpSample W).map normalizeCoordinateWeights := by
  let f := squaredDirectionShares (I := Fin W)
  let g := normalizedGaussianDirection (I := Fin W)
  let T := normalizeCoordinateWeights (W := W)
  let μ := Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))
  have hF : Measurable f := measurable_squaredDirectionShares
  have hG : Measurable g := measurable_normalizedGaussianDirection
  have hT : Measurable T := measurable_normalizeCoordinateWeights W
  have hMap : μ.map f = unitExpSample W := map_standardGaussianSquaredCoordinates_unitExpSample W
  have hEq : f ∘ g = T ∘ f := by
    funext x j
    exact squaredDirectionShares_normalizedGaussianDirection x j
  change (μ.map g).map f = _
  rw [Measure.map_map hF hG, hEq, ← Measure.map_map hT hF, hMap]

def normalizedBlockShareIPR {W : ℕ} (u : Fin W → ℝ) : ℝ :=
  (W : ℝ) * ∑ i : Fin W, (u i) ^ 2

theorem measurable_normalizedBlockShareIPR (W : ℕ) : Measurable (normalizedBlockShareIPR (W := W)) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)

theorem normalizedBlockShareIPR_normalizeCoordinateWeights {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) :
    normalizedBlockShareIPR (normalizeCoordinateWeights x) = powerAverage 2 x / (powerAverage 1 x) ^ 2 := by
  let S := ∑ i : Fin W, x i
  let Q := ∑ i : Fin W, (x i) ^ 2
  have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hP : powerAverage 1 x = S / W := by simp [powerAverage, S]
  rw [hP]
  have hSum : normalizedBlockShareIPR (normalizeCoordinateWeights x) = (W : ℝ) * (Q / S ^ 2) := by
    unfold normalizedBlockShareIPR normalizeCoordinateWeights
    simp_rw [div_pow, ← Finset.sum_div]
    rfl
  rw [hSum]
  change (W : ℝ) * (Q / S ^ 2) = (Q / W) / (S / W) ^ 2
  by_cases hS : S = 0
  · simp [hS]
  · field_simp

theorem exists_normalizedBlockShareIPRTolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ a b : ℝ, |a - 1| < η → |b - 2| < η → |b / a ^ 2 - 2| < ε := by
  let F (p : ℝ × ℝ) := p.2 / p.1 ^ 2
  have hC : ContinuousAt F (1, 2) :=
    continuous_snd.continuousAt.div (continuous_fst.pow 2).continuousAt (by norm_num)
  obtain ⟨η, hη, hF⟩ := Metric.continuousAt_iff.mp hC ε hε
  refine ⟨η, hη, fun a b ha hb ↦ ?_⟩
  have hD : dist (a, b) ((1, 2) : ℝ × ℝ) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    simpa only [Real.dist_eq] using And.intro ha hb
  simpa only [F, one_pow, div_one, Real.dist_eq] using hF hD

theorem eventually_measureReal_sphericalCoordinateShareLaw_IPR_abs_ge_le_rpow {ε : ℝ}
    (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ W : ℕ in atTop,
      (sphericalCoordinateShareLaw W).real {u | ε ≤ |normalizedBlockShareIPR u - 2|} ≤ (W : ℝ) ^ (-D) := by
  obtain ⟨η, hη, hTol⟩ := exists_normalizedBlockShareIPRTolerance hε
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_measureReal_unitExpSample_powerAverage_abs_ge_le_rpow (k := 1) (by decide) hη (D + 1),
    eventually_measureReal_unitExpSample_powerAverage_abs_ge_le_rpow (k := 2) (by decide) hη (D + 1)] with W hW h₁ h₂
  let E : Set (Fin W → ℝ) := {u | ε ≤ |normalizedBlockShareIPR u - 2|}
  let A : Set (Fin W → ℝ) := {x | η ≤ |powerAverage 1 x - 1|}
  let B : Set (Fin W → ℝ) := {x | η ≤ |powerAverage 2 x - 2|}
  have hE : MeasurableSet E := by
    have h := measurableSet_le (measurable_const (a := ε)) ((measurable_normalizedBlockShareIPR W).sub_const 2).norm
    simpa only [Real.norm_eq_abs] using h
  have hSub : normalizeCoordinateWeights ⁻¹' E ⊆ A ∪ B := by
    intro x hx
    by_contra h
    have hA : |powerAverage 1 x - 1| < η := lt_of_not_ge fun hA ↦ h (Or.inl hA)
    have hB : |powerAverage 2 x - 2| < η := lt_of_not_ge fun hB ↦ h (Or.inr hB)
    have hSmall := hTol _ _ hA hB
    change ε ≤ |normalizedBlockShareIPR (normalizeCoordinateWeights x) - 2| at hx
    rw [normalizedBlockShareIPR_normalizeCoordinateWeights (by omega)] at hx
    exact hSmall.not_ge hx
  change (sphericalCoordinateShareLaw W).real E ≤ _
  rw [sphericalCoordinateShareLaw_eq_map_unitExpSample, measureReal_def,
    Measure.map_apply (measurable_normalizeCoordinateWeights W) hE, ← measureReal_def]
  have hW' : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hW₂ : 2 ≤ (W : ℝ) := by exact_mod_cast hW
  have h₁' : (unitExpSample W).real A ≤ (W : ℝ) ^ (-(D + 1)) := by simpa [A] using h₁
  have h₂' : (unitExpSample W).real B ≤ (W : ℝ) ^ (-(D + 1)) := by simpa [B] using h₂
  calc
    _ ≤ (unitExpSample W).real (A ∪ B) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ (unitExpSample W).real A + (unitExpSample W).real B := measureReal_union_le A B
    _ ≤ (W : ℝ) ^ (-(D + 1)) + (W : ℝ) ^ (-(D + 1)) := add_le_add h₁' h₂'
    _ = 2 * (W : ℝ) ^ (-(D + 1)) := by ring
    _ ≤ (W : ℝ) * (W : ℝ) ^ (-(D + 1)) := mul_le_mul_of_nonneg_right hW₂ (by positivity)
    _ = _ := by
      rw [show (W : ℝ) * (W : ℝ) ^ (-(D + 1)) = (W : ℝ) ^ (1 : ℝ) * (W : ℝ) ^ (-(D + 1)) by
        rw [Real.rpow_one], ← Real.rpow_add hW']
      congr 1
      ring

end NHBandPoisson
