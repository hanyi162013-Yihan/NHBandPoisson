module

public import NHBandPoisson.RingBlockMassFluctuation
public import NHBandPoisson.PinnedRingGibbsRootWidthLimit
public import NHBandPoisson.DiscreteObservationMismatch

/-! The rescaled normalized block masses converge to a Brownian bridge
with its spatial mean removed. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_eventually_measureReal_norm_ge_lt_of_weakLimit {X : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 Q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ n in atTop, (P n : Measure X).real {f | (M:ℝ) ≤ ‖f‖} < ε := by
  let A (M : ℕ) : Set X := {f | (M:ℝ) ≤ ‖f‖}
  have hA (M : ℕ) : IsClosed (A M) := isClosed_le continuous_const continuous_norm
  have hZero : Tendsto (fun M : ℕ ↦ (Q : Measure X).real (A M)) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem (Q : Measure X) (fun M ↦ (hA M).measurableSet)
    apply ae_of_all
    intro f
    obtain ⟨M,hM⟩ := exists_nat_gt ‖f‖
    exact (eventually_ge_atTop M).mono fun m hm ↦ not_le.mpr (hM.trans_le (by exact_mod_cast hm))
  obtain ⟨M,hM⟩ := (hZero.eventually (Iio_mem_nhds hε)).exists
  have hLimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP (hA M)
  have hMeasure : (Q : Measure X) (A M) < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q : Measure X) (A M))]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hM
  refine ⟨M,(eventually_lt_of_limsup_lt (hLimsup.trans_lt hMeasure)).mono ?_⟩
  intro n hn
  exact (ENNReal.toReal_lt_toReal (measure_ne_top (P n : Measure X) (A M))
    ENNReal.ofReal_ne_top).mpr hn |>.trans_eq (ENNReal.toReal_ofReal hε.le)

set_option maxHeartbeats 7300000 in
theorem tendsto_ringBlockMassFluctuationLaw_of_path {ℓ : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n)
    {c ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hSmall : Tendsto ε atTop (𝓝 0))
    {P : ∀ n, ProbabilityMeasure (RingIncrements (ℓ n))}
    {Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (hPath : Tendsto (fun n ↦ (P n).map (ringIncrementPathReadout (ℓ n) (c n))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ (P n).map (ringBlockMassFluctuationReadout (ℓ n) (ε n) ∘
      ringIncrementPathReadout (ℓ n) (c n)))
      atTop (𝓝 (Q.map unitIntervalCenteredPath)) := by
  let T (n : ℕ) := ringIncrementPathReadout (ℓ n) (c n)
  let V (n : ℕ) := ringBlockMassFluctuationReadout (ℓ n) (ε n)
  let F (n : ℕ) := unitIntervalCenteredPath ∘ T n
  let G (n : ℕ) := V n ∘ T n
  let μ (n : ℕ) := (P n : Measure (RingIncrements (ℓ n)))
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance
  let S (n : ℕ) := (P n).map (T n)
  have hT (n : ℕ) : Measurable (T n) := (continuous_ringIncrementPathReadout _ _).measurable
  have hF (n : ℕ) : Measurable (F n) := unitIntervalCenteredPath.continuous.measurable.comp (hT n)
  have hG (n : ℕ) : Measurable (G n) :=
    (continuous_ringBlockMassFluctuationReadout (hℓ n) _).measurable.comp (hT n)
  have hLaw : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop
      (𝓝 (Q.map unitIntervalCenteredPath)) := by
    refine ((ProbabilityMeasure.continuous_map unitIntervalCenteredPath.continuous).continuousAt.tendsto.comp
      hPath).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((μ n).map (T n)).map unitIntervalCenteredPath = (μ n).map (F n)
    rw [Measure.map_map unitIntervalCenteredPath.continuous.measurable (hT n)]
  have hResult := tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hLaw ?_
  · exact hResult
  · intro η hη
    apply tendsto_order.mpr
    refine ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg,?_⟩
    intro b hb
    obtain ⟨M,hM⟩ := exists_eventually_measureReal_norm_ge_lt_of_weakLimit
      (show Tendsto S atTop (𝓝 Q) from hPath) hb
    have hSmall₁ : Tendsto (fun n ↦ 4*ε n*(M:ℝ)) atTop (𝓝 0) := by
      have h := (hSmall.const_mul 4).mul_const (M:ℝ)
      simpa only [mul_zero,zero_mul] using h
    have hSmall₂ : Tendsto (fun n ↦ 12*ε n*(M:ℝ)^2) atTop (𝓝 0) := by
      have h := (hSmall.const_mul 12).mul_const ((M:ℝ)^2)
      simpa only [mul_zero,zero_mul] using h
    filter_upwards [hM,hSmall₁.eventually (Iio_mem_nhds zero_lt_one),hSmall₂.eventually (Iio_mem_nhds hη)]
      with n hn h₁ h₂
    let B : Set C(unitInterval, ℝ) := {f | (M:ℝ) ≤ ‖f‖}
    have hB : MeasurableSet B := (isClosed_le continuous_const continuous_norm).measurableSet
    have hSub : {y | η < dist (F n y) (G n y)} ⊆ T n ⁻¹' B := by
      intro y hy
      by_contra h
      have hNorm : ‖T n y‖ ≤ M := (lt_of_not_ge h).le
      have hMean : ringPathSiteMean (ℓ n) (T n y) = unitIntervalPathMean (T n y) := by
        rw [ringPathSiteMean_apply,unitIntervalPathMean_ringIncrementPathReadout (hℓ n)]
      have hClose := norm_ringBlockMassFluctuation_sub_centered_le (hℓ n) (hε n)
        (Nat.cast_nonneg M) h₁.le (T n y) hNorm hMean
      have hD : dist (F n y) (G n y) ≤ 12*ε n*(M:ℝ)^2 := by
        rw [dist_comm,dist_eq_norm]
        exact hClose
      exact (not_lt_of_ge (hD.trans h₂.le)) hy
    refine (measureReal_mono hSub).trans_lt ?_
    change (μ n).real (T n ⁻¹' B) < b
    rw [← map_measureReal_apply (hT n) hB]
    exact hn

theorem tendsto_positiveRingReferenceBlockMassFluctuationLaw_of_rootWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/Real.sqrt (W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringBlockMassFluctuationReadout (k n+1) (Real.sqrt (((k n+1:ℕ):ℝ)/(W n:ℝ))) ∘
        ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 ((quadraticRingBrownianBridgePathLaw (‖z‖^2) (sq_nonneg ‖z‖) hBulk).map
        unitIntervalCenteredPath)) := by
  have hWp (n : ℕ) : 0 < (W n:ℝ) :=
    Nat.cast_pos.mpr ((by decide : 0 < 31).trans_le (hW n))
  have hPos (n : ℕ) : 0 < Real.sqrt (((k n+1:ℕ):ℝ)/(W n:ℝ)) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (hWp n))
  have hInv : Tendsto (fun n ↦ (Real.sqrt (W n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)
  have hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 0) := by
    have h := hScale.mul hInv
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    rw [div_eq_mul_inv,mul_assoc,← mul_inv,← pow_two,Real.sq_sqrt (hWp n).le,← div_eq_mul_inv]
  have hSmall : Tendsto (fun n ↦ Real.sqrt (((k n+1:ℕ):ℝ)/(W n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hRatio
  exact tendsto_ringBlockMassFluctuationLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n)) hPos hSmall
    (tendsto_positiveRingReferenceInterpolatedPathLaw_of_rootWidth z hBulk k W hk hK a hW hWidth hScale)

end NHBandPoisson
