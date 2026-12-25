module

public import NHBandPoisson.CyclicGaussianBridgeCoupling
public import NHBandPoisson.StandardGaussianProductSupTail
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling

/-! The cyclic Gaussian path limit persists for an arbitrary convergent
sequence of bulk energies. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

namespace NHBandPoisson

open PlanarPoissonSample

def ringGaussianBridgeAmplitude (q : ℝ) : ℝ := (Real.sqrt (2 * (1 - q) / 3))⁻¹

theorem tendsto_ringGaussianBridgeAmplitude {q : ℕ → ℝ} {q₀ : ℝ} (h₀ : q₀ < 1)
    (h : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n ↦ ringGaussianBridgeAmplitude (q n)) atTop (𝓝 (ringGaussianBridgeAmplitude q₀)) := by
  apply Tendsto.inv₀ _ (Real.sqrt_pos.mpr (by positivity [sub_pos.mpr h₀])).ne'
  exact (Real.continuous_sqrt.tendsto _).comp (((tendsto_const_nhds.sub h).const_mul (2 : ℝ)).div_const 3)

private theorem map_ringPath_prod_dirac_smul (P : ProbabilityMeasure C(unitInterval, ℝ)) (c : ℝ) :
    (P.prod (diracProba c)).map (fun p : C(unitInterval, ℝ) × ℝ ↦ p.2 • p.1) =
      P.map (fun f ↦ c • f) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure C(unitInterval, ℝ)).prod (Measure.dirac c)).map
    (fun p : C(unitInterval, ℝ) × ℝ ↦ p.2 • p.1) = _
  rw [Measure.prod_dirac]
  have h : Measurable (fun f : C(unitInterval, ℝ) ↦ (f, c)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map (by fun_prop) h]
  rfl

private theorem map_ringLinearGaussianSample_eq_scaled_half (k : ℕ) (c : ℝ) :
    (Measure.pi (fun _ : Fin (k + 1) ↦ gaussianReal 0 1)).map
      (fun x ↦ c • ringIidGaussianPathSample k x) =
    ((quadraticRingInterpolatedPathLaw (1 / 2) 1 (k + 1) : Measure C(unitInterval, ℝ))).map
      (fun f ↦ (Real.sqrt (1 / 3) * c) • f) := by
  rw [quadraticRingInterpolatedPathLaw_eq_cyclicGaussianSample (κ := 1 / 3) (ρ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one,
    Measure.map_map (by fun_prop) (continuous_ringCyclicGaussianPathSample _ _ _).measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, ringCyclicGaussianPathSample, cyclicInnovationMatrix,
    zero_smul, sub_zero, inv_one, Matrix.one_mulVec, smul_smul]
  have h : 0 < Real.sqrt (1 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [show Real.sqrt (1 / 3 : ℝ) * c * (Real.sqrt (1 / 3 : ℝ))⁻¹ = c by
    field_simp [h.ne']]

private theorem quadraticRingBridgeScale_eq_amp (q : ℝ) (hq : q < 1) :
    quadraticRingBridgeScale q = ringGaussianBridgeAmplitude q * (Real.sqrt poissonSwitchVarianceRate)⁻¹ := by
  unfold quadraticRingBridgeScale ringGaussianBridgeAmplitude
  rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity [sub_pos.mpr hq]), mul_inv]

private theorem map_quadraticRingBridge_half_rescale {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (quadraticRingBrownianBridgePathLaw (1 / 2) (by norm_num) (by norm_num)).map
        (fun f ↦ (Real.sqrt (1 / 3) * ringGaussianBridgeAmplitude q) • f) =
      quadraticRingBrownianBridgePathLaw q hq hq' := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
    quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge hq hq']
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun f : C(unitInterval, ℝ) ↦ (Real.sqrt (1 / 3) * ringGaussianBridgeAmplitude q) • f)
    (Measure.map (fun f : C(unitInterval, ℝ) ↦ quadraticRingBridgeScale (1 / 2) • f)
      (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext f
  simp only [Function.comp_apply, smul_smul]
  congr 1
  rw [quadraticRingBridgeScale_eq_amp q hq', quadraticRingBridgeScale_eq_amp _ (by norm_num)]
  have h₀ : 0 < Real.sqrt (1 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold ringGaussianBridgeAmplitude
  rw [show (2 * (1 - 1 / 2) / 3 : ℝ) = 1 / 3 by norm_num]
  field_simp [h₀.ne']

set_option maxHeartbeats 3000000 in
theorem tendsto_quadraticRingInterpolatedPathLaw_bridge_of_varyingEnergy
    (q : ℕ → ℝ) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    Tendsto (fun n ↦ quadraticRingInterpolatedPathLaw (q n) (W n) (k n + 1)) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) := by
  choose κ ρ hκ hρ hd hb using fun n ↦ exists_flatScore_cyclicFactor_parameters (hq n) hδ hδ' (hBulk n)
  let ν (n : ℕ) := Measure.pi (fun _ : Fin (k n + 1) ↦ gaussianReal 0 1)
  let F (n : ℕ) (x : Fin (k n + 1) → ℝ) := ringGaussianBridgeAmplitude (q n) • ringIidGaussianPathSample (k n) x
  let G (n : ℕ) := ringCyclicGaussianPathSample (κ n) (ρ n) (k n)
  let B := quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀'
  let a (n : ℕ) := Real.sqrt (1 / 3) * ringGaussianBridgeAmplitude (q n)
  let a₀ := Real.sqrt (1 / 3) * ringGaussianBridgeAmplitude q₀
  have hF (n : ℕ) : Measurable (F n) := ((continuous_ringIidGaussianPathSample _).const_smul
    (ringGaussianBridgeAmplitude (q n))).measurable
  have hG (n : ℕ) : Measurable (G n) := (continuous_ringCyclicGaussianPathSample _ _ _).measurable
  have hK : Tendsto (fun n ↦ k n + 1) atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hk
  have hP := tendsto_quadraticRingInterpolatedPathLaw_bridge (q := 1 / 2) (by norm_num) (by norm_num)
    (fun n ↦ k n + 1) (fun _ ↦ Nat.zero_lt_succ _) hK (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  have ha : Tendsto a atTop (𝓝 a₀) :=
    (tendsto_ringGaussianBridgeAmplitude hq₀' hQL).const_mul (Real.sqrt (1 / 3))
  have hD := continuous_diracProba.continuousAt.tendsto.comp ha
  have hProd := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hP.prodMk_nhds hD)
  have hJ := (ProbabilityMeasure.continuous_map (show Continuous
    (fun p : C(unitInterval, ℝ) × ℝ ↦ p.2 • p.1) from continuous_snd.smul continuous_fst)).continuousAt.tendsto.comp hProd
  change Tendsto (fun n ↦ ((quadraticRingInterpolatedPathLaw (1 / 2) 1 (k n + 1)).prod
    (diracProba (a n))).map _) atTop (𝓝 (((quadraticRingBrownianBridgePathLaw (1 / 2) (by norm_num) (by norm_num)).prod
      (diracProba a₀)).map _)) at hJ
  simp_rw [map_ringPath_prod_dirac_smul] at hJ
  rw [map_quadraticRingBridge_half_rescale hq₀ hq₀'] at hJ
  have hFL : Tendsto (fun n ↦ observationLaw (ν n) (hF n)) atTop (𝓝 B) := by
    refine hJ.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    exact (map_ringLinearGaussianSample_eq_scaled_half (k n) (ringGaussianBridgeAmplitude (q n))).symm
  have hClose : ∀ ε > 0, Tendsto (fun n ↦ (ν n).real {x | ε < dist (F n x) (G n x)}) atTop (𝓝 0) := by
    intro ε hε
    let C := (24 : ℝ) / δ ^ 2
    have hC : 0 < C := by unfold C; positivity
    let r (n : ℕ) := (ε / C) * Real.sqrt ((k n + 1 : ℕ) : ℝ)
    have hr (n : ℕ) : 0 < r n := mul_pos (div_pos hε hC) (Real.sqrt_pos.mpr (by positivity))
    have hBound (n : ℕ) (x : Fin (k n + 1) → ℝ) :
        dist (F n x) (G n x) ≤ C * (‖x‖ / Real.sqrt ((k n + 1 : ℕ) : ℝ)) := by
      rw [dist_comm, dist_eq_norm]
      have hρ' : |ρ n| < 1 := by linarith only [hδ, hρ n]
      have he := ringCyclicGaussianVarianceScale_eq (by linarith only [hκ n]) hρ' (hd n) (hb n)
      have h := norm_ringCyclicGaussianPathSample_sub_le hδ (hκ n) (hρ n) (k n) x
      rw [he] at h
      exact h
    have hM (n : ℕ) : (ν n).real {x | ε < dist (F n x) (G n x)} ≤
        3 / ((ε / C) ^ 4 * ((k n + 1 : ℕ) : ℝ)) := by
      have hS : {x | ε < dist (F n x) (G n x)} ⊆ {x | r n < ‖x‖} := by
        intro x hx
        have h := (show ε < dist (F n x) (G n x) from hx).trans_le (hBound n x)
        have hs : 0 < Real.sqrt ((k n + 1 : ℕ) : ℝ) := by positivity
        exact (lt_div_iff₀ hs).mp ((div_lt_iff₀ hC).mpr (by linarith only [h]))
      refine ((measureReal_mono hS).trans (measureReal_standardGaussianProduct_norm_gt_le _ (hr n))).trans_eq ?_
      have hs := Real.sq_sqrt (by positivity : 0 ≤ ((k n + 1 : ℕ) : ℝ))
      unfold r
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (Real.sqrt _) 2 2, hs]
      field_simp [(div_pos hε hC).ne', show (((k n + 1 : ℕ) : ℝ)) ≠ 0 by positivity]
    have hLim : Tendsto (fun n ↦ 3 / ((ε / C) ^ 4 * ((k n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hK)).const_mul
        (3 / (ε / C) ^ 4)
      rw [mul_zero] at h
      exact h.congr fun n ↦ by simp only [Function.comp_apply, div_eq_mul_inv, mul_inv, mul_assoc]
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hM hLim
  have h := tendsto_observationLaw_of_dist_tendsto_zero ν hF hG hFL hClose
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact (quadraticRingInterpolatedPathLaw_eq_cyclicGaussianSample (by linarith only [hκ n])
    (by linarith only [hδ, hρ n]) (hd n) (hb n) (hW n) (k n)).symm

end NHBandPoisson
