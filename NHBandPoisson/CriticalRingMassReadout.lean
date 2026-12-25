module

public import NHBandPoisson.RingBlockMassFluctuation
public import NHBandPoisson.UniformRingBlockGrid

/-! A converging log-mass profile at a nonvanishing scale gives the
exponential profile divided by its spatial mean. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson

theorem tendsto_ringPathSiteMean (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n)
    (hLen : Tendsto ℓ atTop atTop) (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ ringPathSiteMean (ℓ n) f) atTop (𝓝 (unitIntervalPathMean f)) := by
  let (n : ℕ) : NeZero (ℓ n) := ⟨(hℓ n).ne'⟩
  let π : C(ℝ, unitInterval) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound (f.comp π) (2 * ‖f‖) (fun x y ↦ by
    rw [Real.dist_eq]
    have hx : |f (π x)| ≤ ‖f‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (π x)
    have hy : |f (π y)| ≤ ‖f‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (π y)
    exact (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring)))
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt.tendsto.comp
    (tendsto_uniformRingBlockCoordinateLaw ℓ hLen)
  have he (n : ℕ) : (∫ u, g u ∂(uniformRingBlockCoordinateLaw (ℓ n) : Measure ℝ)) =
      ringPathSiteMean (ℓ n) f := by
    let m := ℓ n
    let : Nonempty (Fin m) := ⟨⟨0, hℓ n⟩⟩
    change (∫ u, g u ∂(uniformOn (univ : Set (Fin m))).map blockCoordinate) = _
    have hU : uniformOn (univ : Set (Fin m)) = ((m : ℝ≥0∞)⁻¹) • Measure.count := by
      ext U hU
      rw [uniformOn_univ, Fintype.card_fin, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
    rw [integral_map (Measurable.of_discrete : Measurable (blockCoordinate (L := m))).aemeasurable
      g.continuous.measurable.aestronglyMeasurable, hU,
      integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ringPathSiteMean_apply, div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change f (projIcc 0 1 zero_le_one (blockCoordinate j)) = f (quadraticRingSiteTime j)
    congr 1
    have hj : blockCoordinate j ∈ Icc (0 : ℝ) 1 := (quadraticRingSiteTime j).property
    rw [projIcc_of_mem _ hj]
    rfl
  have he₀ : (∫ u, g u ∂uniformBlockLocationLaw) = unitIntervalPathMean f :=
    (unitIntervalPathMean_eq_integral f).symm
  change Tendsto (fun n ↦ ∫ u, g u ∂(uniformRingBlockCoordinateLaw (ℓ n) : Measure ℝ)) atTop
    (𝓝 (∫ u, g u ∂uniformBlockLocationLaw)) at h
  simpa only [he, he₀] using h

theorem tendsto_ringPathSiteMean_of_tendsto (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n)
    (hLen : Tendsto ℓ atTop atTop) {f : ℕ → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)}
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ ringPathSiteMean (ℓ n) (f n)) atTop (𝓝 (unitIntervalPathMean g)) := by
  have hD : Tendsto (fun n ↦ ‖f n - g‖) atTop (𝓝 0) := by
    have h' := (h.sub (tendsto_const_nhds (x := g))).norm
    simpa only [sub_self, norm_zero] using h'
  have hE : Tendsto (fun n ↦ ringPathSiteMean (ℓ n) (f n - g)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ringPathSiteMean_le (hℓ n) (f n - g) (fun t ↦ by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f n - g) t)) hD)
  have hF := hE.add (tendsto_ringPathSiteMean ℓ hℓ hLen g)
  simpa only [map_sub, sub_add_cancel, zero_add] using hF

def ringScaledBlockMassPath (ℓ : ℕ) (a : ℝ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (ringPathSiteMean ℓ (exponentialPath a f))⁻¹ • exponentialPath a f

def unitIntervalNormalizedExponentialPath (a : ℝ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (unitIntervalPathMean (exponentialPath a f))⁻¹ • exponentialPath a f

theorem unitIntervalPathMean_exponentialPath_pos (a : ℝ) (f : C(unitInterval, ℝ)) :
    0 < unitIntervalPathMean (exponentialPath a f) := by
  rw [unitIntervalPathMean_eq_integral]
  let : NeZero unitIntervalUniformReal := ⟨IsProbabilityMeasure.ne_zero _⟩
  have hi := integrable_unitIntervalPathProduct (exponentialPath a f) 1
  simp only [ContinuousMap.one_apply, mul_one, exponentialPath_apply] at hi ⊢
  exact integral_exp_pos hi

theorem continuous_ringScaledBlockMassPath {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℝ) :
    Continuous (ringScaledBlockMassPath ℓ a) := by
  have hE := continuous_exponentialPath a
  exact (((ringPathSiteMean ℓ).continuous.comp hE).inv₀
    (fun f ↦ (ringPathSiteMean_exponentialPath_pos hℓ a f).ne')).smul hE

theorem continuous_unitIntervalNormalizedExponentialPath (a : ℝ) :
    Continuous (unitIntervalNormalizedExponentialPath a) := by
  have hE := continuous_exponentialPath a
  exact ((unitIntervalPathMean.continuous.comp hE).inv₀
    (fun f ↦ (unitIntervalPathMean_exponentialPath_pos a f).ne')).smul hE

theorem tendsto_ringScaledBlockMassPath_of_tendsto (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n)
    (hLen : Tendsto ℓ atTop atTop) {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {f : ℕ → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ ringScaledBlockMassPath (ℓ n) (a n) (f n)) atTop
      (𝓝 (unitIntervalNormalizedExponentialPath a₀ g)) := by
  have hE : Tendsto (fun n ↦ exponentialPath (a n) (f n)) atTop (𝓝 (exponentialPath a₀ g)) :=
    ((⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).continuous_postcomp.tendsto (a₀ • g)).comp (ha.smul hf)
  have hMean := tendsto_ringPathSiteMean_of_tendsto ℓ hℓ hLen hE
  exact (hMean.inv₀ (unitIntervalPathMean_exponentialPath_pos a₀ g).ne').smul hE

theorem ringScaledBlockMassPath_at_site (k : ℕ) {c : ℝ} (hc : 0 < c)
    (y : RingIncrements (k + 1)) (j : Fin (k + 1)) :
    ringScaledBlockMassPath (k + 1) c⁻¹ (ringIncrementPathReadout (k + 1) c y)
      (quadraticRingSiteTime j) =
      ((k + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j := by
  have h := ringBlockMassFluctuationReadout_at_site k hc y j
  rw [ringBlockMassFluctuationReadout_apply] at h
  have he := (div_eq_iff (inv_ne_zero hc.ne')).mp h
  rw [mul_comm (c * _), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at he
  change (ringPathSiteMean (k + 1) (exponentialPath c⁻¹ (ringIncrementPathReadout (k + 1) c y)))⁻¹ *
    Real.exp (c⁻¹ * ringIncrementPathReadout (k + 1) c y (quadraticRingSiteTime j)) = _
  rw [← div_eq_inv_mul]
  linarith only [he]

end NHBandPoisson
