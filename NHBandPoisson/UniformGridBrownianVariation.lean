module

public import NHBandPoisson.DyadicBrownianWeightedQuadraticVariation
public import NHBandPoisson.UnitIntervalNormalizedMassGaps

/-! Brownian quadratic variation on regular grids with arbitrary
numbers of sites. The grid lengths may increase along any sufficiently
sparse subsequence. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

open PlanarPoissonSample

def unitUniformGrid (N : ℕ) (i : Fin (N+1)) : unitInterval :=
  ⟨(i.val:ℝ)/(N:ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg _)⟩

@[simp] theorem unitUniformGrid_zero (N : ℕ) : unitUniformGrid N 0 = 0 := by
  apply Subtype.ext
  simp [unitUniformGrid]

theorem monotone_unitUniformGrid (N : ℕ) : Monotone (unitUniformGrid N) := by
  intro i j h
  change (i.val:ℝ)/(N:ℝ) ≤ (j.val:ℝ)/(N:ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem unitUniformGrid_adjacent_sub (N : ℕ) (i : Fin N) :
    (unitUniformGrid N i.succ:ℝ)-(unitUniformGrid N i.castSucc:ℝ) = (N:ℝ)⁻¹ := by
  change ((i.val+1:ℕ):ℝ)/(N:ℝ)-(i.val:ℝ)/(N:ℝ) = _
  rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_div]

theorem dist_unitUniformGrid_adjacent (N : ℕ) (i : Fin N) :
    dist (unitUniformGrid N i.succ) (unitUniformGrid N i.castSucc) = (N:ℝ)⁻¹ := by
  change |(unitUniformGrid N i.succ:ℝ)-(unitUniformGrid N i.castSucc:ℝ)| = _
  rw [unitUniformGrid_adjacent_sub,abs_of_nonneg (by positivity)]

def unitUniformGridIncrements (N : ℕ) (f : C(unitInterval, ℝ)) (i : Fin N) : ℝ :=
  f (unitUniformGrid N i.succ)-f (unitUniformGrid N i.castSucc)

theorem continuous_unitUniformGridIncrements (N : ℕ) :
    Continuous (unitUniformGridIncrements N) :=
  continuous_pi fun _ ↦ (continuous_eval_const _).sub (continuous_eval_const _)

def unitUniformGridWeightedVariation (N : ℕ) (g f : C(unitInterval, ℝ)) : ℝ :=
  ∑ i : Fin N, g (unitUniformGrid N i.castSucc)*(unitUniformGridIncrements N f i)^2

theorem continuous_unitUniformGridWeightedVariation (N : ℕ) (g : C(unitInterval, ℝ)) :
    Continuous (unitUniformGridWeightedVariation N g) :=
  continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).comp (continuous_unitUniformGridIncrements N)).fun_pow 2).const_mul _

def unitUniformGridVariation (N : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  ∑ i : Fin N, (unitUniformGridIncrements N f i)^2

theorem unitUniformGridVariation_eq_weighted_one (N : ℕ) (f : C(unitInterval, ℝ)) :
    unitUniformGridVariation N f = unitUniformGridWeightedVariation N 1 f := by
  simp [unitUniformGridVariation,unitUniformGridWeightedVariation]

theorem continuous_unitUniformGridVariation (N : ℕ) : Continuous (unitUniformGridVariation N) := by
  rw [show unitUniformGridVariation N = unitUniformGridWeightedVariation N 1 from
    funext (unitUniformGridVariation_eq_weighted_one N)]
  exact continuous_unitUniformGridWeightedVariation N 1

theorem unitUniformGrid_castSucc_eq_siteTime (N : ℕ) (i : Fin N) :
    unitUniformGrid N i.castSucc = quadraticRingSiteTime i := by
  apply Subtype.ext
  rfl

theorem abs_unitUniformGridWeightedVariation_sub_le (N : ℕ) (g h f : C(unitInterval, ℝ)) :
    |unitUniformGridWeightedVariation N g f-unitUniformGridWeightedVariation N h f| ≤
      ‖g-h‖*unitUniformGridVariation N f := by
  simp only [unitUniformGridWeightedVariation,unitUniformGridVariation,
    ← Finset.sum_sub_distrib,← sub_mul,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (sq_nonneg (unitUniformGridIncrements N f i))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (g-h).norm_coe_le_norm _

theorem poissonSwitchBrownianPathLaw_map_monotoneGridIncrements {N : ℕ}
    (t : Fin (N+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map
      (fun (f : C(unitInterval, ℝ)) (i : Fin N) ↦ f (t i.succ)-f (t i.castSucc)) =
        Measure.pi (fun i : Fin N ↦ gaussianReal 0
          (((t i.succ:ℝ)-(t i.castSucc:ℝ))*poissonSwitchVarianceRate).toNNReal) := by
  let S := poissonInterpolatedSwitchPathEval t
  let D (x : Fin (N+1) → ℝ) (i : Fin N) := x i.succ-x i.castSucc
  let P := poissonJointSwitchIncrementGaussianLimitLaw (fun i : Fin N ↦ (t i.castSucc:ℝ))
    (fun i ↦ (t i.succ:ℝ))
  have hS := (continuous_poissonInterpolatedSwitchPathEval t).measurable
  have hD : Measurable D :=
    Measurable.of_eval (fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
  have he := poissonSwitchBrownianPathLaw_eval t hT h₀
  rw [← poissonCumulativeSwitchGaussianLimitLaw_eq_Brownian _
    (fun _ _ hij ↦ (hT hij : (t _) ≤ t _)) (by simp [h₀])] at he
  have hLaw : (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map S =
      (P : Measure (Fin N → ℝ)).map switchIncrementPrefixSum :=
    congrArg (fun Q : ProbabilityMeasure (Fin (N+1) → ℝ) ↦ (Q : Measure (Fin (N+1) → ℝ))) he
  change (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map (D ∘ S) = _
  rw [← Measure.map_map hD hS,hLaw,Measure.map_map hD (continuous_switchIncrementPrefixSum N).measurable]
  have hId : D ∘ switchIncrementPrefixSum = id := by
    funext x i
    change switchIncrementPrefixSum x i.succ-switchIncrementPrefixSum x i.castSucc = x i
    rw [switchIncrementPrefixSum_succ]
    ring
  rw [hId,Measure.map_id]
  rfl

theorem poissonSwitchBrownianPathLaw_map_unitUniformGridIncrements (N : ℕ) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map (unitUniformGridIncrements N) =
      Measure.pi (fun _ : Fin N ↦ gaussianReal 0
        (poissonSwitchVarianceRate/(N:ℝ)).toNNReal) := by
  unfold unitUniformGridIncrements
  rw [poissonSwitchBrownianPathLaw_map_monotoneGridIncrements _ (monotone_unitUniformGrid N)
    (unitUniformGrid_zero N)]
  simp only [unitUniformGrid_adjacent_sub,div_eq_mul_inv,mul_comm]

theorem measure_poissonSwitchBrownian_weightedUniformGridVariation_deviation_le
    {N : ℕ} (hN : 0 < N) (g : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
      {f | ε ≤ |unitUniformGridWeightedVariation N g f - poissonSwitchVarianceRate*ringPathSiteMean N g|} ≤
      ENNReal.ofReal (‖g‖^2*gaussianStandardFourthMoment*poissonSwitchVarianceRate^2/ε^2)*
        ((N:ℝ≥0∞)⁻¹) := by
  let v : ℝ≥0 := (poissonSwitchVarianceRate/(N:ℝ)).toNNReal
  let w (i : Fin N) := g (unitUniformGrid N i.castSucc)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hv : (v:ℝ) = poissonSwitchVarianceRate/(N:ℝ) :=
    Real.coe_toNNReal _ (div_nonneg poissonSwitchVarianceRate_nonneg hN'.le)
  have hW (i : Fin N) : |w i| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]
    exact g.norm_coe_le_norm _
  have he : (∑ i, w i)*(v:ℝ) = poissonSwitchVarianceRate*ringPathSiteMean N g := by
    rw [hv,ringPathSiteMean_apply]
    simp only [w,unitUniformGrid_castSucc_eq_siteTime]
    ring
  have hC : Continuous (fun x : Fin N → ℝ ↦ ∑ i, w i*(x i)^2) :=
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).fun_pow 2).const_mul _
  have hs : MeasurableSet {x : Fin N → ℝ | ε ≤ |(∑ i, w i*(x i)^2) -
      poissonSwitchVarianceRate*ringPathSiteMean N g|} :=
    measurableSet_le measurable_const (hC.sub continuous_const).abs.measurable
  have h := measure_weightedSquareSum_gaussianPi_deviation_le N v w hW hε
  dsimp only at h
  rw [he,← poissonSwitchBrownianPathLaw_map_unitUniformGridIncrements,
    Measure.map_apply (continuous_unitUniformGridIncrements N).measurable hs] at h
  refine h.trans_eq ?_
  rw [hv]
  have hR : (N:ℝ)*‖g‖^2*gaussianStandardFourthMoment*(poissonSwitchVarianceRate/(N:ℝ))^2/ε^2 =
      (‖g‖^2*gaussianStandardFourthMoment*poissonSwitchVarianceRate^2/ε^2)*(N:ℝ)⁻¹ := by
    field_simp [hN'.ne',hε.ne']
  rw [hR,ENNReal.ofReal_mul (by positivity [gaussianStandardFourthMoment_nonneg]),
    ENNReal.ofReal_inv_of_pos hN',ENNReal.ofReal_natCast]

theorem ae_tendsto_poissonSwitchBrownian_weightedUniformGridVariation
    (N : ℕ → ℕ) (hN : ∀ m, 2^m ≤ N m) (g : C(unitInterval, ℝ)) :
    ∀ᵐ f ∂(poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)),
      Tendsto (fun m ↦ unitUniformGridWeightedVariation (N m) g f) atTop
        (𝓝 (poissonSwitchVarianceRate*unitIntervalPathMean g)) := by
  let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let E (m : ℕ) (f : C(unitInterval, ℝ)) :=
    unitUniformGridWeightedVariation (N m) g f-poissonSwitchVarianceRate*ringPathSiteMean (N m) g
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have hP (m : ℕ) : 0 < N m := (pow_pos (by decide : 0 < (2:ℕ)) m).trans_le (hN m)
  have hE (j : ℕ) : ∀ᵐ f ∂μ, ∀ᶠ m in atTop, |E m f| < e j := by
    let A (m : ℕ) := {f | e j ≤ |E m f|}
    let K := ENNReal.ofReal (‖g‖^2*gaussianStandardFourthMoment*poissonSwitchVarianceRate^2/(e j)^2)
    have he : 0 < e j := by dsimp [e]; positivity
    have hB (m : ℕ) : μ (A m) ≤ K*(2⁻¹:ℝ≥0∞)^m := by
      refine (measure_poissonSwitchBrownian_weightedUniformGridVariation_deviation_le (hP m) g he).trans ?_
      rw [← ENNReal.inv_pow]
      have hCast : (2:ℝ≥0∞)^m ≤ (N m:ℝ≥0∞) := by exact_mod_cast hN m
      exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr hCast) zero_le
    have hS : (∑' m, μ (A m)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB)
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
  have hLen : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hMean := (tendsto_ringPathSiteMean N hP hLen g).const_mul poissonSwitchVarianceRate
  simpa only [E,sub_add_cancel,zero_add] using hErr.add hMean

theorem ae_tendsto_poissonSwitchBrownian_all_weightedUniformGridVariation
    (N : ℕ → ℕ) (hN : ∀ m, 2^m ≤ N m) :
    ∀ᵐ f ∂(poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)), ∀ g : C(unitInterval, ℝ),
      Tendsto (fun m ↦ unitUniformGridWeightedVariation (N m) g f) atTop
        (𝓝 (poissonSwitchVarianceRate*unitIntervalPathMean g)) := by
  apply ae_tendsto_all_weightedQuadraticVariation_of_each _ poissonSwitchVarianceRate_nonneg
    (fun m ↦ unitUniformGridWeightedVariation (N m)) (fun m ↦ unitUniformGridVariation (N m))
    (fun m ↦ abs_unitUniformGridWeightedVariation_sub_le (N m))
    (ae_tendsto_poissonSwitchBrownian_weightedUniformGridVariation N hN)
  simpa only [unitUniformGridVariation_eq_weighted_one,unitIntervalPathMean_one,mul_one] using
    ae_tendsto_poissonSwitchBrownian_weightedUniformGridVariation N hN 1

end NHBandPoisson
