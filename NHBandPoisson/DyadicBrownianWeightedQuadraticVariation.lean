module

public import NHBandPoisson.DyadicBrownianQuadraticVariation
public import NHBandPoisson.GaussianWeightedSquareDeviation
public import NHBandPoisson.CriticalRingMassReadout

/-! Brownian squared increments converge along the dyadic grids
against every continuous weight on a single full-measure event. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

open PlanarPoissonSample

def unitDyadicWeightedQuadraticVariation (m : ℕ) (g f : C(unitInterval, ℝ)) : ℝ :=
  ∑ i : Fin (2^m), g (unitDyadicGrid m i.castSucc)*(unitDyadicPathIncrements m f i)^2

theorem continuous_unitDyadicWeightedQuadraticVariation (m : ℕ) (g : C(unitInterval, ℝ)) :
    Continuous (unitDyadicWeightedQuadraticVariation m g) :=
  continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).comp (continuous_unitDyadicPathIncrements m)).fun_pow 2).const_mul _

theorem abs_unitDyadicWeightedQuadraticVariation_sub_le (m : ℕ) (g h f : C(unitInterval, ℝ)) :
    |unitDyadicWeightedQuadraticVariation m g f-unitDyadicWeightedQuadraticVariation m h f| ≤
      ‖g-h‖*unitDyadicQuadraticVariation m f := by
  simp only [unitDyadicWeightedQuadraticVariation,unitDyadicQuadraticVariation,
    ← Finset.sum_sub_distrib,← sub_mul,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (sq_nonneg (unitDyadicPathIncrements m f i))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (g-h).norm_coe_le_norm _

private theorem dyadicSiteMean_eq (m : ℕ) (g : C(unitInterval, ℝ)) :
    ringPathSiteMean (2^m) g =
      (∑ i : Fin (2^m), g (unitDyadicGrid m i.castSucc))/((2^m:ℕ):ℝ) := by
  rw [ringPathSiteMean_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Subtype.ext
  simp [quadraticRingSiteTime,unitDyadicGrid_val]

theorem measure_poissonSwitchBrownian_weightedDyadicQuadraticVariation_deviation_le
    (m : ℕ) (g : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
      {f | ε ≤ |unitDyadicWeightedQuadraticVariation m g f -
        poissonSwitchVarianceRate*ringPathSiteMean (2^m) g|} ≤
      ENNReal.ofReal (‖g‖^2*gaussianStandardFourthMoment*poissonSwitchVarianceRate^2/ε^2)*
        (2⁻¹:ℝ≥0∞)^m := by
  let N := 2^m
  let v : ℝ≥0 := (poissonSwitchVarianceRate/(N:ℝ)).toNNReal
  let w (i : Fin N) := g (unitDyadicGrid m i.castSucc)
  let T := unitDyadicPathIncrements m
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hv : (v:ℝ) = poissonSwitchVarianceRate/(N:ℝ) :=
    Real.coe_toNNReal _ (div_nonneg poissonSwitchVarianceRate_nonneg hN.le)
  have hW (i : Fin N) : |w i| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]
    exact g.norm_coe_le_norm _
  have he : (∑ i, w i)*(v:ℝ) = poissonSwitchVarianceRate*ringPathSiteMean N g := by
    rw [hv,show ringPathSiteMean N g = (∑ i, w i)/(N:ℝ) from dyadicSiteMean_eq m g]
    ring
  have hC : Continuous (fun x : Fin N → ℝ ↦ ∑ i, w i*(x i)^2) :=
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).fun_pow 2).const_mul _
  have hs : MeasurableSet {x : Fin N → ℝ | ε ≤ |(∑ i, w i*(x i)^2) -
      poissonSwitchVarianceRate*ringPathSiteMean N g|} :=
    measurableSet_le measurable_const (continuous_abs.comp (hC.sub continuous_const)).measurable
  have h := measure_weightedSquareSum_gaussianPi_deviation_le N v w hW hε
  dsimp only at h
  rw [he,← poissonSwitchBrownianPathLaw_map_unitDyadicPathIncrements,
    Measure.map_apply (continuous_unitDyadicPathIncrements m).measurable hs] at h
  refine h.trans_eq ?_
  rw [hv]
  have hR : (N:ℝ)*‖g‖^2*gaussianStandardFourthMoment*(poissonSwitchVarianceRate/(N:ℝ))^2/ε^2 =
      (‖g‖^2*gaussianStandardFourthMoment*poissonSwitchVarianceRate^2/ε^2)*(N:ℝ)⁻¹ := by
    field_simp [hN.ne',hε.ne']
  rw [hR,ENNReal.ofReal_mul (by positivity [gaussianStandardFourthMoment_nonneg])]
  unfold N
  rw [Nat.cast_pow,Nat.cast_ofNat,← inv_pow,ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]

theorem ae_tendsto_poissonSwitchBrownian_weightedDyadicQuadraticVariation (g : C(unitInterval, ℝ)) :
    ∀ᵐ f ∂(poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop
        (𝓝 (poissonSwitchVarianceRate*unitIntervalPathMean g)) := by
  let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let E (m : ℕ) (f : C(unitInterval, ℝ)) :=
    unitDyadicWeightedQuadraticVariation m g f-poissonSwitchVarianceRate*ringPathSiteMean (2^m) g
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have hE (j : ℕ) : ∀ᵐ f ∂μ, ∀ᶠ m in atTop, |E m f| < e j := by
    let A (m : ℕ) := {f | e j ≤ |E m f|}
    let K := ENNReal.ofReal (‖g‖^2*gaussianStandardFourthMoment*poissonSwitchVarianceRate^2/(e j)^2)
    have he : 0 < e j := by dsimp [e]; positivity
    have hS : (∑' m, μ (A m)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun m ↦
        measure_poissonSwitchBrownian_weightedDyadicQuadraticVariation_deviation_le m g he))
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
    exact (ae_eventually_notMem (μ := μ) hS).mono fun _ h ↦ h.mono fun _ hm ↦ lt_of_not_ge hm
  filter_upwards [ae_all_iff.mpr hE] with f hf
  have hErr : Tendsto (fun m ↦ E m f) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hf j] with m hm
    rw [Real.dist_eq,sub_zero]
    exact hm.trans hj
  have hMean := (tendsto_ringPathSiteMean_of_tendsto (fun m ↦ 2^m) (fun _ ↦ by positivity)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    (tendsto_const_nhds (x := g))).const_mul poissonSwitchVarianceRate
  simpa only [E,sub_add_cancel,zero_add] using hErr.add hMean

theorem ae_tendsto_all_weightedQuadraticVariation_of_each
    (μ : Measure C(unitInterval, ℝ)) {v : ℝ} (hv : 0 ≤ v)
    (V : ℕ → C(unitInterval, ℝ) → C(unitInterval, ℝ) → ℝ)
    (Q : ℕ → C(unitInterval, ℝ) → ℝ)
    (hDiff : ∀ m g h f, |V m g f-V m h f| ≤ ‖g-h‖*Q m f)
    (hEach : ∀ g : C(unitInterval, ℝ), ∀ᵐ f ∂μ,
      Tendsto (fun m ↦ V m g f) atTop (𝓝 (v*unitIntervalPathMean g)))
    (hTotal : ∀ᵐ f ∂μ, Tendsto (fun m ↦ Q m f) atTop (𝓝 v)) :
    ∀ᵐ f ∂μ, ∀ g : C(unitInterval, ℝ),
      Tendsto (fun m ↦ V m g f) atTop (𝓝 (v*unitIntervalPathMean g)) := by
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense C(unitInterval, ℝ)
  let : Countable S := hS.to_subtype
  have hTests := ae_all_iff.mpr (fun g : S ↦ hEach g.1)
  filter_upwards [hTests,hTotal] with f hf hQV
  intro g
  let L := v • unitIntervalPathMean
  change Tendsto (fun m ↦ V m g f) atTop (𝓝 (L g))
  let B := v+1
  let C := B+‖L‖
  have hC : 0 < C := by dsimp [C,B]; positivity [hv]
  have hB : ∀ᶠ m in atTop, Q m f ≤ B :=
    (hQV.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ h ↦ h.le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h,hh,hd⟩ := hDense.exists_dist_lt g (show 0 < ε/(2*C) by positivity)
  have hD : dist g h*C < ε/2 := by
    have h' : dist g h < ε/(2*C) := by simpa only [dist_comm] using hd
    have h'' := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp h'
    linarith only [h'']
  have hhLimit := (Metric.tendsto_nhds.mp (hf ⟨h,hh⟩)) (ε/2) (by positivity)
  filter_upwards [hB,hhLimit] with m hm₀ hm₁
  let x := V m g f
  let y := V m h f
  have hxy : dist x y ≤ dist g h*B := by
    rw [Real.dist_eq,dist_eq_norm]
    exact (hDiff m g h f).trans
      (mul_le_mul_of_nonneg_left hm₀ (norm_nonneg _))
  have hL : dist (L h) (L g) ≤ ‖L‖*dist g h := by
    rw [dist_comm (L h),dist_eq_norm,dist_eq_norm,← map_sub]
    exact L.le_opNorm _
  have he : dist x (L g) ≤ dist x y+dist y (L h)+dist (L h) (L g) := by
    calc
      _ ≤ dist x y+dist y (L g) := dist_triangle _ _ _
      _ ≤ _ := by linarith only [dist_triangle y (L h) (L g)]
  change dist y (L h) < ε/2 at hm₁
  change dist x (L g) < ε
  dsimp only [C] at hD
  nlinarith only [he,hxy,hm₁,hL,hD]

theorem ae_tendsto_all_weightedDyadicQuadraticVariation_of_each
    (μ : Measure C(unitInterval, ℝ)) {v : ℝ} (hv : 0 ≤ v)
    (hEach : ∀ g : C(unitInterval, ℝ), ∀ᵐ f ∂μ,
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop (𝓝 (v*unitIntervalPathMean g)))
    (hTotal : ∀ᵐ f ∂μ, Tendsto (fun m ↦ unitDyadicQuadraticVariation m f) atTop (𝓝 v)) :
    ∀ᵐ f ∂μ, ∀ g : C(unitInterval, ℝ),
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop (𝓝 (v*unitIntervalPathMean g)) :=
  ae_tendsto_all_weightedQuadraticVariation_of_each μ hv
    unitDyadicWeightedQuadraticVariation unitDyadicQuadraticVariation
    abs_unitDyadicWeightedQuadraticVariation_sub_le hEach hTotal

theorem ae_tendsto_poissonSwitchBrownian_all_weightedDyadicQuadraticVariation :
    ∀ᵐ f ∂(poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)), ∀ g : C(unitInterval, ℝ),
      Tendsto (fun m ↦ unitDyadicWeightedQuadraticVariation m g f) atTop
        (𝓝 (poissonSwitchVarianceRate*unitIntervalPathMean g)) :=
  ae_tendsto_all_weightedDyadicQuadraticVariation_of_each _ poissonSwitchVarianceRate_nonneg
    ae_tendsto_poissonSwitchBrownian_weightedDyadicQuadraticVariation
    ae_tendsto_poissonSwitchBrownian_dyadicQuadraticVariation

end NHBandPoisson
