module

public import NHBandPoisson.NormalizedMassJointMomentReadout

/-! Every fixed mixed moment of the finite mass maximum, participation
and exponential entropy converges along a critical profile weak limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem integrable_and_integral_pow_map_of_massReadout_bounds
    {P : ProbabilityMeasure C(unitInterval, ℝ)} {F : C(unitInterval, ℝ) → ℝ}
    (hF : Measurable F) (d p : ℕ)
    (hBound : ∀ᵐ f ∂(P : Measure C(unitInterval, ℝ)), 0 ≤ F f ∧ F f ≤ ‖f‖^d)
    (hI : Integrable (fun f ↦ ‖f‖^(d*p)) (P : Measure C(unitInterval, ℝ))) :
    Integrable (fun x ↦ (max 0 x)^p) (P.map F : Measure ℝ) ∧
      (∫ x, (max 0 x)^p ∂(P.map F : Measure ℝ)) = ∫ f, (F f)^p ∂(P : Measure C(unitInterval, ℝ)) ∧
      (∫ x, (max 0 x)^p ∂(P.map F : Measure ℝ)) ≤ ∫ f, ‖f‖^(d*p) ∂(P : Measure C(unitInterval, ℝ)) := by
  let μ := (P : Measure C(unitInterval, ℝ))
  let H (x : ℝ) := (max 0 x)^p
  have hH : Measurable H := (continuous_const.max continuous_id).measurable.pow_const p
  have hEq : H ∘ F =ᵐ[μ] fun f ↦ (F f)^p := by
    filter_upwards [hBound] with f hf
    change (max 0 (F f))^p = _
    rw [max_eq_right hf.1]
  have hDom : ∀ᵐ f ∂μ, ‖(F f)^p‖ ≤ ‖f‖^(d*p) := by
    filter_upwards [hBound] with f hf
    rw [Real.norm_of_nonneg (pow_nonneg hf.1 _),pow_mul]
    exact pow_le_pow_left₀ hf.1 hf.2 p
  have hFI : Integrable (fun f ↦ (F f)^p) μ := hI.mono' (hF.pow_const p).aestronglyMeasurable hDom
  have hMap : Integrable H (P.map F : Measure ℝ) :=
    (integrable_map_measure hH.aestronglyMeasurable hF.aemeasurable).mpr (hFI.congr hEq.symm)
  have hVal : (∫ x, H x ∂(P.map F : Measure ℝ)) = ∫ f, (F f)^p ∂μ := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map hF.aemeasurable hH.aestronglyMeasurable]
    exact integral_congr_ae hEq
  refine ⟨hMap,hVal,?_⟩
  change (∫ x, H x ∂(P.map F : Measure ℝ)) ≤ _
  rw [hVal]
  exact integral_mono_ae hFI hI (hDom.mono fun f hf ↦ by
    rw [Real.norm_eq_abs] at hf
    exact (le_abs_self _).trans hf)

set_option maxHeartbeats 11000000 in
theorem tendsto_integral_criticalRingGridJointMoment_of_weakLimit
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B)
    (left : Bool) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLimit :
      let P (n : ℕ) := (if left then leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
        else rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
        (ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ))
      Tendsto (P ∘ ψ) atTop (𝓝 R)) (a b c : ℕ) :
    let P (n : ℕ) := (if left then leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
      else rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ))
    Tendsto (fun n ↦ ∫ f, ringBlockMassJointMomentReadout (k (ψ n)+1) a b c f
      ∂(P (ψ n) : Measure C(unitInterval, ℝ))) atTop
      (𝓝 (∫ f, unitIntervalMassJointMomentReadout a b c f ∂(R : Measure C(unitInterval, ℝ)))) := by
  intro P
  let X := C(unitInterval, ℝ)
  let d := a+b+c
  let ℓ (n : ℕ) := k (ψ n)+1
  let F (n : ℕ) := ringBlockMassJointMomentReadout (ℓ n) a b c
  let G := unitIntervalMassJointMomentReadout a b c
  let Q := R.map G
  let ν (n : ℕ) := (P (ψ n)).map (F n)
  let C (x : ℝ) := max 0 x
  have hA : 0 < ratio+1 := by positivity
  have hBound : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  have hRP := exists_eventually_integral_norm_pow_rightEigenlineScaledBlockMass_le
    m k z hk hK hz hWidth hA hB hBound hEnergy (d*2)
  have hLP := exists_eventually_integral_norm_pow_leftEigenlineScaledBlockMass_le
    m k z hk hK hz hWidth hA hB hBound hEnergy (d*2)
  have hMom : ∃ K > (0:ℝ), ∀ᶠ n in atTop, (∫ f, ‖f‖^(d*2) ∂(P n : Measure X)) ≤ K := by
    cases left
    · simpa [P] using hRP
    · simpa [P] using hLP
  obtain ⟨K,_,hKbound⟩ := hMom
  obtain ⟨J,_,hCompare,hRI⟩ := exists_event_comparison_and_moments_of_criticalMassProfile_weakLimit
    m k z hk hK hz hWidth hRatioPos hB hRatio hEnergy hψ (R := R) (by
      cases left
      · exact Or.inl (by simpa [P] using hLimit)
      · exact Or.inr (by simpa [P] using hLimit))
  have hF (n : ℕ) : Measurable (F n) := (continuous_ringBlockMassJointMomentReadout _ _ _ _).measurable
  have hG : Continuous G := continuous_unitIntervalMassJointMomentReadout _ _ _
  have hLen : Tendsto ℓ atTop atTop :=
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK).comp hψ.tendsto_atTop
  have hW : Tendsto ν atTop (𝓝 Q) := tendsto_probabilityMeasure_map_of_varying_readout
    (show Tendsto (P ∘ ψ) atTop (𝓝 R) from hLimit) F hF G hG
    (fun φ hφ _ _ hf ↦ tendsto_ringBlockMassJointMomentReadout_of_tendsto (ℓ ∘ φ)
      (fun _ ↦ Nat.succ_pos _) (hLen.comp hφ) hf a b c)
  have hFinite (n : ℕ) : ∀ᵐ f ∂(P (ψ n) : Measure X), 0 ≤ F n f ∧ F n f ≤ ‖f‖^d := by
    let S := ringScaledBlockMassReadout (ℓ n) (((m (ψ n)+2:ℕ):ℝ))
    let μ := (if left then leftEigenlineIncrementLaw (m (ψ n)) (k (ψ n)) (hk (ψ n)) (z (ψ n))
      else rightEigenlineIncrementLaw (m (ψ n)) (k (ψ n)) (hk (ψ n)) (z (ψ n)))
    let A := {f : X | 0 ≤ F n f ∧ F n f ≤ ‖f‖^d}
    have hS : Measurable S := (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
    have hA : MeasurableSet A := (measurableSet_le measurable_const (hF n)).inter
      (measurableSet_le (hF n) (continuous_norm.measurable.pow_const d))
    change ∀ᵐ f ∂(μ : Measure (RingIncrements (ℓ n))).map S, f ∈ A
    exact (ae_map_iff hS.aemeasurable hA).mpr (ae_of_all _ fun y ↦
      ringBlockMassJointMomentReadout_scaledReadout_bounds (k (ψ n)) a b c _ y)
  have hLimitDom : ∀ᵐ f ∂(R : Measure X), 0 ≤ G f ∧ G f ≤ ‖f‖^d := by
    let A := {f : X | 0 ≤ G f ∧ G f ≤ ‖f‖^d}
    let T := unitIntervalNormalizedExponentialPath (Real.sqrt ratio)
    let μ := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one : Measure X)
    have hT : Measurable T := (continuous_unitIntervalNormalizedExponentialPath _).measurable
    have hA : MeasurableSet A := (measurableSet_le measurable_const hG.measurable).inter
      (measurableSet_le hG.measurable (continuous_norm.measurable.pow_const d))
    have hRef : ∀ᵐ f ∂μ.map T, f ∈ A := (ae_map_iff hT.aemeasurable hA).mpr
      (ae_of_all _ fun f ↦ unitIntervalMassJointMomentReadout_bounds a b c (T f)
        (fun t ↦ (unitIntervalNormalizedExponentialPath_pos _ f t).le)
        (unitIntervalPathMean_normalizedExponentialPath _ f))
    have hZero : (μ.map T) Aᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hRef.mono fun _ h ↦ fun hn ↦ hn h)
    have h := hCompare Aᶜ hA.compl
    change (R : Measure X).real Aᶜ ≤ J*Real.sqrt ((μ.map T).real Aᶜ) at h
    rw [measureReal_def (μ := μ.map T),hZero,ENNReal.toReal_zero,Real.sqrt_zero,mul_zero] at h
    have hZ : (R : Measure X) Aᶜ = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm h measureReal_nonneg)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZ] with f hf
    exact Classical.byContradiction (fun hn ↦ hf hn)
  have hPI (n p : ℕ) : Integrable (fun f ↦ ‖f‖^p) (P (ψ n) : Measure X) :=
    integrable_norm_pow_map_ringScaledBlockMassReadout (k (ψ n)) (by positivity) _ p
  have hFn (n p : ℕ) := integrable_and_integral_pow_map_of_massReadout_bounds (hF n) d p
    (hFinite n) (hPI n (d*p))
  have hGn (p : ℕ) := integrable_and_integral_pow_map_of_massReadout_bounds hG.measurable d p
    hLimitDom (hRI (d*p)).1
  have hSq : ∀ᶠ n in atTop, Integrable (fun x ↦ (C x)^2) (ν n : Measure ℝ) ∧
      (∫ x, (C x)^2 ∂(ν n : Measure ℝ)) ≤ K := by
    filter_upwards [hψ.tendsto_atTop.eventually hKbound] with n hn
    exact ⟨(hFn n 2).1,(hFn n 2).2.2.trans hn⟩
  have hQI : Integrable C (Q : Measure ℝ) := by simpa only [pow_one] using (hGn 1).1
  have hNI (n : ℕ) : Integrable C (ν n : Measure ℝ) := by simpa only [pow_one] using (hFn n 1).1
  have h := tendsto_integral_of_weakProbability_of_eventually_square_bound hW
    (show Continuous C from continuous_const.max continuous_id) (fun _ ↦ le_max_left _ _) hQI hNI hSq
  have hValQ : (∫ x, C x ∂(Q : Measure ℝ)) = ∫ f, G f ∂(R : Measure X) := by
    simpa only [pow_one] using (hGn 1).2.1
  rw [hValQ] at h
  refine h.congr fun n ↦ ?_
  simpa only [pow_one] using (hFn n 1).2.1

end NHBandPoisson
