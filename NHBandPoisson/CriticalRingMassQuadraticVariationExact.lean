module

public import NHBandPoisson.DyadicBridgeWeightedQuadraticVariation
public import NHBandPoisson.UnitIntervalNormalizedMassGaps

/-! The chain rule for normalized exponentials identifies the
mass quadratic variation as the log variation weighted by mass squared. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def pathGridIncrements {N : ℕ} (t : Fin (N+1) → unitInterval)
    (f : C(unitInterval, ℝ)) (i : Fin N) : ℝ := f (t i.succ)-f (t i.castSucc)

def pathGridVariation {N : ℕ} (t : Fin (N+1) → unitInterval) (f : C(unitInterval, ℝ)) : ℝ :=
  ∑ i : Fin N, (pathGridIncrements t f i)^2

theorem continuous_pathGridVariation {N : ℕ} (t : Fin (N+1) → unitInterval) :
    Continuous (pathGridVariation t) :=
  continuous_finsetSum _ fun i _ ↦
    ((continuous_eval_const (t i.succ)).sub (continuous_eval_const (t i.castSucc))).fun_pow 2

def pathGridWeightedVariation {N : ℕ} (t : Fin (N+1) → unitInterval)
    (g f : C(unitInterval, ℝ)) : ℝ :=
  ∑ i : Fin N, g (t i.castSucc)*(pathGridIncrements t f i)^2

theorem eventually_abs_scaledGridPathIncrements_le
    {N : ℕ → ℕ} (t : ∀ m, Fin (N m+1) → unitInterval)
    (hMesh : ∀ η > (0:ℝ), ∀ᶠ m in atTop, ∀ i : Fin (N m), dist (t m i.succ) (t m i.castSucc) < η)
    (a : ℝ) (f : C(unitInterval, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ i : Fin (N m), |a*pathGridIncrements (t m) f i| ≤ δ := by
  let g := a • f
  have hU : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp hU δ hδ
  filter_upwards [hMesh η hη] with m hm i
  have he := (h (hm i)).le
  simpa only [Real.dist_eq,g,ContinuousMap.smul_apply,smul_eq_mul,← mul_sub,pathGridIncrements] using he

theorem eventually_abs_scaledDyadicPathIncrements_le (a : ℝ) (f : C(unitInterval, ℝ))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m in atTop, ∀ i : Fin (2^m), |a*unitDyadicPathIncrements m f i| ≤ δ := by
  apply eventually_abs_scaledGridPathIncrements_le unitDyadicGrid _ a f hδ
  intro η hη
  have hT : Tendsto (fun m : ℕ ↦ ((2:ℝ)^m)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  filter_upwards [hT.eventually (Iio_mem_nhds hη)] with m hm i
  rwa [dist_unitDyadicGrid_adjacent]

private theorem abs_sq_exp_sub_one_sub_sq_le (x : ℝ) {δ : ℝ} (hδ : δ ≤ 1) (hx : |x| ≤ δ) :
    |(Real.exp x-1)^2-x^2| ≤ 3*δ*x^2 := by
  let d := Real.exp x-1-x
  have hd : |d| ≤ x^2 := Real.abs_exp_sub_one_sub_id_le (hx.trans hδ)
  have hsq : x^2 ≤ |x| := by
    rw [← sq_abs,pow_two]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx.trans hδ)
  have h₂ : |d+2*x| ≤ 3*δ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    linarith only [hd,hsq,hx]
  rw [show (Real.exp x-1)^2-x^2 = d*(d+2*x) by unfold d; ring,abs_mul]
  exact (mul_le_mul hd h₂ (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem tendsto_massGridVariation_sub_weightedLog_zero
    {N : ℕ → ℕ} (t : ∀ m, Fin (N m+1) → unitInterval)
    (hMesh : ∀ η > (0:ℝ), ∀ᶠ m in atTop, ∀ i : Fin (N m), dist (t m i.succ) (t m i.castSucc) < η)
    (a : ℝ) (f : C(unitInterval, ℝ)) {v : ℝ}
    (hQ : Tendsto (fun m ↦ pathGridVariation (t m) f) atTop (𝓝 v)) :
    let g := unitIntervalNormalizedExponentialPath a f
    Tendsto (fun m ↦ pathGridVariation (t m) g -
      a^2*pathGridWeightedVariation (t m) (g^2) f) atTop (𝓝 0) := by
  intro g
  have hv : 0 ≤ v := ge_of_tendsto hQ (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let C := 3*‖g‖^2*a^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQBound : ∀ᶠ m in atTop, pathGridVariation (t m) f ≤ v+1 :=
    (hQ.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ h ↦ h.le
  have hBound (m : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
      (hInc : ∀ i : Fin (N m), |a*pathGridIncrements (t m) f i| ≤ δ) :
      |pathGridVariation (t m) g-a^2*pathGridWeightedVariation (t m) (g^2) f| ≤
        δ*C*pathGridVariation (t m) f := by
    let I := pathGridIncrements (t m) f
    let G (i : Fin (N m)) := g (t m i.castSucc)
    have hExp (i : Fin (N m)) :
        pathGridIncrements (t m) g i = G i*(Real.exp (a*I i)-1) := by
      unfold pathGridIncrements G I g unitIntervalNormalizedExponentialPath
      simp only [ContinuousMap.smul_apply,smul_eq_mul,exponentialPath_apply]
      rw [show a*f (t m i.succ) =
        a*f (t m i.castSucc)+a*(f (t m i.succ)-f (t m i.castSucc)) by ring,
        Real.exp_add]
      simp only [pathGridIncrements]
      ring
    have he (i : Fin (N m)) :
        (pathGridIncrements (t m) g i)^2-a^2*((g^2) (t m i.castSucc)*(I i)^2) =
          (G i)^2*((Real.exp (a*I i)-1)^2-(a*I i)^2) := by
      rw [hExp,ContinuousMap.pow_apply]
      change (G i*(Real.exp (a*I i)-1))^2-a^2*(G i^2*I i^2) = _
      ring
    have hG (i : Fin (N m)) : (G i)^2 ≤ ‖g‖^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm (t m i.castSucc)) 2
      rw [Real.norm_eq_abs,sq_abs] at h
      exact h
    have hSum : pathGridVariation (t m) g-a^2*pathGridWeightedVariation (t m) (g^2) f =
        ∑ i : Fin (N m), (G i)^2*((Real.exp (a*I i)-1)^2-(a*I i)^2) := by
      unfold pathGridVariation pathGridWeightedVariation
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ ↦ he i)
    rw [hSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    change _ ≤ δ*C*(∑ i : Fin (N m), (I i)^2)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (sq_nonneg (G i))]
    refine (mul_le_mul (hG i) (abs_sq_exp_sub_one_sub_sq_le (a*I i) hδ₁ (hInc i))
      (abs_nonneg _) (sq_nonneg ‖g‖)).trans_eq ?_
    unfold C
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := C*(v+1)
  let δ := min 1 (ε/(D+1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hε' : δ*D < ε := by
    have h := (le_div_iff₀ (by linarith : 0 < D+1)).mp (min_le_right (1:ℝ) (ε/(D+1)))
    change δ*(D+1) ≤ ε at h
    nlinarith only [h,hδ]
  filter_upwards [hQBound,eventually_abs_scaledGridPathIncrements_le t hMesh a f hδ] with m hm hI
  rw [Real.dist_eq,sub_zero]
  exact (hBound m δ hδ.le hδ₁ hI).trans_lt
    (((mul_le_mul_of_nonneg_left hm (mul_nonneg hδ.le hC)).trans_eq (by unfold D; ring)).trans_lt hε')

theorem tendsto_massQuadraticVariation_sub_weightedLog_zero
    (a : ℝ) (f : C(unitInterval, ℝ)) {v : ℝ}
    (hQ : Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop (𝓝 v)) :
    let g := unitIntervalNormalizedExponentialPath a f
    Tendsto (fun m ↦ unitDyadicQuadraticVariation m g -
      a^2*unitDyadicWeightedQuadraticVariation m (g^2) f) atTop (𝓝 0) := by
  apply tendsto_massGridVariation_sub_weightedLog_zero unitDyadicGrid _ a f hQ
  intro η hη
  have hT : Tendsto (fun m : ℕ ↦ ((2:ℝ)^m)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  filter_upwards [hT.eventually (Iio_mem_nhds hη)] with m hm i
  rwa [dist_unitDyadicGrid_adjacent]

theorem ae_tendsto_massQuadraticVariation_exact_of_absolutelyContinuous_normalizedBridge
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ)
    (R : Measure C(unitInterval, ℝ))
    (hAC : R ≪ ((quadraticRingBrownianBridgePathLaw q hq hq').map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂R, Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop
      (𝓝 ((a^2/(2*(1-q)/3))*unitIntervalPathMean (f^2))) := by
  let G := unitIntervalNormalizedExponentialPath a
  let v := 1/(2*(1-q)/3)
  let L (f : C(unitInterval, ℝ)) := (a^2/(2*(1-q)/3))*unitIntervalPathMean (f^2)
  have hL : Continuous L := (unitIntervalPathMean.continuous.comp (continuous_id.pow 2)).const_mul _
  let D : Set C(unitInterval, ℝ) := {f | Tendsto (fun m ↦ unitDyadicQuadraticVariation m f-L f) atTop (𝓝 0)}
  have hD : MeasurableSet D := measurableSet_tendsto _ fun m ↦
    ((continuous_unitDyadicQuadraticVariation m).sub hL).measurable
  have hRef : ∀ᵐ f ∂R, f ∈ D := by
    apply hAC.ae_le
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable hD).mpr
    filter_upwards [ae_tendsto_quadraticRingBrownianBridge_dyadicQuadraticVariation hq hq',
      ae_tendsto_quadraticRingBrownianBridge_all_weightedDyadicQuadraticVariation hq hq'] with f hf hw
    have h := (tendsto_massQuadraticVariation_sub_weightedLog_zero a f hf).add ((hw ((G f)^2)).const_mul (a^2))
    have hV : a^2*(v*unitIntervalPathMean ((G f)^2)) = L (G f) := by dsimp [L,v]; ring
    change Tendsto (fun m ↦ unitDyadicQuadraticVariation m (G f)-L (G f)) atTop (𝓝 0)
    have hQ : Tendsto (fun m ↦ unitDyadicQuadraticVariation m (G f)) atTop (𝓝 (L (G f))) := by
      rw [← hV]
      simpa only [G,v,sub_add_cancel,zero_add] using h
    simpa only [sub_self] using hQ.sub (tendsto_const_nhds (x := L (G f)))
  filter_upwards [hRef] with f hf
  change Tendsto (fun m ↦ unitDyadicQuadraticVariation m f-L f) atTop (𝓝 0) at hf
  simpa only [sub_add_cancel,zero_add] using hf.add (tendsto_const_nhds (x := L f))

end NHBandPoisson
