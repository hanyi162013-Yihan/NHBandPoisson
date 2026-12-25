module

public import NHBandPoisson.SubcriticalRingEigenlineMomentBounds
public import NHBandPoisson.WeakMeasureUniformMoment
public import NHBandPoisson.CenteredBridgeEnergyExponentialMoment

/-! Every fixed joint moment of finite participation and entropy deficits
converges to the corresponding moment of the centered-energy limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem integrable_and_integral_pow_centeredBridgeEnergyLaw_origin (p : ℕ) (hp : p ≤ 2) :
    let μ := (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
    Integrable (fun x ↦ x^p) μ ∧
      (∫ x, x^p ∂μ) = if p = 0 then 1 else if p = 1 then 1/8 else 7/320 := by
  intro μ
  obtain ⟨hI,hI₂,hMean,hSecond⟩ := quadraticRingCenteredBridgeEnergyLaw_moments le_rfl zero_lt_one
  change (∫ x, x ∂μ) = 1 / (2 * (1 - (0:ℝ)) / 3) / 12 at hMean
  change (∫ x, x^2 ∂μ) = (1 / (2 * (1 - (0:ℝ)) / 3))^2 * (7/720) at hSecond
  norm_num at hMean hSecond
  interval_cases p
  · simp
  · simpa using
      (show Integrable (fun x ↦ x) μ ∧ (∫ x, x ∂μ) = 1/8 from ⟨hI,hMean⟩)
  · norm_num
    exact ⟨hI₂,hSecond⟩

set_option maxHeartbeats 12000000 in
private theorem tendsto_ringBlockMassSecondOrder_joint_moment_of_weak_limit
    (m k : ℕ → ℕ) (P : ∀ n, ProbabilityMeasure (RingIncrements (k n+1)))
    (hWeak : Tendsto (fun n ↦ (P n).map (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ))) atTop
      (𝓝 ((quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one).map unitIntervalMassSecondOrderReadout)))
    (a b : ℕ)
    {B : ℝ} (hMoment : ∀ᶠ n in atTop,
      (∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^((a+b)*2)
        ∂(P n : Measure (RingIncrements (k n+1)))) ≤ B) :
    Tendsto (fun n ↦ ∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^a *
      (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).2^b
      ∂(P n : Measure (RingIncrements (k n+1)))) atTop
      (𝓝 ((∫ x, x^(a+b) ∂(quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ))/(2:ℝ)^b)) := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let O (n : ℕ) := ringBlockMassSecondOrderObservation (k n) (W n)
  let ν (n : ℕ) := (P n).map (O n)
  let R := quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one
  let Q := R.map unitIntervalMassSecondOrderReadout
  let E := quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one
  let D (x : ℝ) := (x,x/2)
  let G (p : ℝ × ℝ) := (max 0 p.1)^a*(max 0 p.2)^b
  have hD : Continuous D := continuous_id.prodMk (continuous_id.div_const _)
  have hG : Continuous G :=
    ((continuous_const.max continuous_fst).pow _).mul ((continuous_const.max continuous_snd).pow _)
  have hG₀ (p : ℝ × ℝ) : 0 ≤ G p := mul_nonneg (pow_nonneg (le_max_left _ _) _) (pow_nonneg (le_max_left _ _) _)
  have hW (n : ℕ) : 0 ≤ W n := Nat.cast_nonneg _
  have hO (n : ℕ) : Measurable (O n) := measurable_ringBlockMassSecondOrderObservation _ _
  have hOrder (n : ℕ) (y : RingIncrements (k n+1)) :
      0 ≤ (O n y).2 ∧ (O n y).2 ≤ (O n y).1 ∧ (O n y).1 ≤ W n :=
    ringBlockMassSecondOrderObservation_order _ (hW n) y
  have hEval (n : ℕ) (y : RingIncrements (k n+1)) :
      G (O n y) = (O n y).1^a*(O n y).2^b := by
    obtain ⟨h₀,h₁,_⟩ := hOrder n y
    simp only [G,max_eq_right (h₀.trans h₁),max_eq_right h₀]
  have hLe (n : ℕ) (y : RingIncrements (k n+1)) : G (O n y) ≤ (O n y).1^(a+b) := by
    obtain ⟨h₀,h₁,_⟩ := hOrder n y
    rw [hEval,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ b) (pow_nonneg (h₀.trans h₁) a)
  have hBound (n : ℕ) (y : RingIncrements (k n+1)) : G (O n y) ≤ (W n)^(a+b) := by
    obtain ⟨h₀,h₁,h₂⟩ := hOrder n y
    exact (hLe n y).trans (pow_le_pow_left₀ (h₀.trans h₁) h₂ _)
  have hPpow (n p : ℕ) : Integrable (fun y ↦ G (O n y)^p) (P n : Measure (RingIncrements (k n+1))) :=
    integrable_of_measurable_abs_le ((hG.measurable.comp (hO n)).pow_const p) fun y ↦ by
      rw [abs_of_nonneg (pow_nonneg (hG₀ _) _)]
      exact pow_le_pow_left₀ (hG₀ _) (hBound n y) p
  have hHigh (n : ℕ) : Integrable (fun y ↦ (O n y).1^((a+b)*2)) (P n : Measure (RingIncrements (k n+1))) :=
    integrable_of_measurable_abs_le ((hO n).fst.pow_const ((a+b)*2)) fun y ↦ by
      obtain ⟨h₀,h₁,h₂⟩ := hOrder n y
      rw [abs_of_nonneg (pow_nonneg (h₀.trans h₁) _)]
      exact pow_le_pow_left₀ (h₀.trans h₁) h₂ _
  have hPI (n p : ℕ) : Integrable (fun x ↦ (G x)^p) (ν n : Measure (ℝ × ℝ)) :=
    (integrable_map_measure (hG.measurable.pow_const p).aestronglyMeasurable
      (hO n).aemeasurable).mpr (hPpow n p)
  have hGMap (n p : ℕ) :
      (∫ x, (G x)^p ∂(ν n : Measure (ℝ × ℝ))) =
      ∫ y, G (O n y)^p ∂(P n : Measure (RingIncrements (k n+1))) :=
    integral_map (hO n).aemeasurable (hG.measurable.pow_const p).aestronglyMeasurable
  have hSq : ∀ᶠ n in atTop, Integrable (fun x ↦ (G x)^2) (ν n : Measure (ℝ × ℝ)) ∧
      (∫ x, (G x)^2 ∂(ν n : Measure (ℝ × ℝ))) ≤ B := by
    filter_upwards [hMoment] with n hn
    refine ⟨hPI n 2,?_⟩
    rw [hGMap]
    have he (y : RingIncrements (k n+1)) : G (O n y)^2 ≤ (O n y).1^((a+b)*2) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (hG₀ _) (hLe n y) 2
    exact (integral_mono (hPpow n 2) (hHigh n) he).trans hn
  have hMap : Q = E.map D := by
    apply ProbabilityMeasure.toMeasure_injective
    change (R : Measure C(unitInterval, ℝ)).map unitIntervalMassSecondOrderReadout =
      ((R : Measure C(unitInterval, ℝ)).map unitIntervalPathEnergy).map D
    rw [Measure.map_map hD.measurable continuous_unitIntervalPathEnergy.measurable]
    congr 1
    funext f
    simp only [D,Function.comp_apply,unitIntervalMassSecondOrderReadout,
      unitIntervalPathMean_sq_eq_unitIntervalPathEnergy]
  have hEq : (G ∘ D) =ᵐ[(E : Measure ℝ)] fun x ↦ x^(a+b)/(2:ℝ)^b := by
    filter_upwards [ae_quadraticRingCenteredBridgeEnergyLaw_nonneg le_rfl zero_lt_one] with x hx
    have hHalf : 0 ≤ x/2 := by positivity
    simp only [G,D,Function.comp_apply,max_eq_right hx,max_eq_right hHalf,div_pow,pow_add]
    ring
  have hEI := integrable_pow_quadraticRingCenteredBridgeEnergyLaw le_rfl zero_lt_one (a+b)
  have hQI : Integrable G (Q : Measure (ℝ × ℝ)) := by
    rw [hMap,ProbabilityMeasure.toMeasure_map,
      integrable_map_measure hG.measurable.aestronglyMeasurable hD.measurable.aemeasurable]
    exact (hEI.div_const _).congr hEq.symm
  have hMean : (∫ x, G x ∂(Q : Measure (ℝ × ℝ))) =
      (∫ x, x^(a+b) ∂(E : Measure ℝ))/(2:ℝ)^b := by
    rw [hMap,ProbabilityMeasure.toMeasure_map,integral_map hD.measurable.aemeasurable hG.measurable.aestronglyMeasurable]
    change (∫ x, (G ∘ D) x ∂(E : Measure ℝ)) = _
    rw [integral_congr_ae hEq,integral_div]
  have h := tendsto_integral_of_weakProbability_of_eventually_square_bound
    (show Tendsto ν atTop (𝓝 Q) from hWeak) hG hG₀ hQI (fun n ↦ by simpa only [pow_one] using hPI n 1) hSq
  rw [hMean] at h
  refine h.congr fun n ↦ ?_
  have h := hGMap n 1
  simpa only [pow_one,hEval] using h

theorem tendsto_rightEigenline_blockMassSecondOrder_all_joint_moments
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (a b : ℕ) :
    Tendsto (fun n ↦ ∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^a *
      (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).2^b
      ∂(rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) atTop
      (𝓝 ((∫ x, x^(a+b) ∂(quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ))/(2:ℝ)^b)) := by
  have hU : ∃ B : ℝ, ∀ᶠ n in atTop,
      (∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^((a+b)*2)
        ∂(rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) ≤ B := by
    by_cases h : (a+b)*2 = 0
    · exact ⟨1,Eventually.of_forall (fun n ↦ by simp [h])⟩
    · obtain ⟨B,_,hMoment⟩ := exists_eventually_integral_pow_rightEigenline_blockMassSecondOrder_fst_le
        m k z hk hz hWidth hScale hEnergy ((a+b)*2) (Nat.pos_of_ne_zero h)
      exact ⟨B,hMoment⟩
  obtain ⟨B,hMoment⟩ := hU
  exact tendsto_ringBlockMassSecondOrder_joint_moment_of_weak_limit m k _
    (tendsto_rightEigenline_blockMassSecondOrderLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy)
    a b hMoment

theorem tendsto_leftEigenline_blockMassSecondOrder_all_joint_moments
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (a b : ℕ) :
    Tendsto (fun n ↦ ∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^a *
      (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).2^b
      ∂(leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) atTop
      (𝓝 ((∫ x, x^(a+b) ∂(quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ))/(2:ℝ)^b)) := by
  simp only [leftEigenlineIncrementLaw_eq_right_conj]
  exact tendsto_rightEigenline_blockMassSecondOrder_all_joint_moments m k
    (fun n ↦ Complex.conjCLE (z n)) hk hK
    (fun n ↦ by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hz n)
    hWidth hScale (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hEnergy) a b

theorem tendsto_rightEigenline_blockMassSecondOrder_joint_moment
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (a b : ℕ) (hDegree : a+b ≤ 2) :
    Tendsto (fun n ↦ ∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^a *
      (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).2^b
      ∂(rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) atTop
      (𝓝 ((if a+b = 0 then 1 else if a+b = 1 then 1/8 else 7/320)/(2:ℝ)^b)) := by
  have h := tendsto_rightEigenline_blockMassSecondOrder_all_joint_moments m k z hk hK hz hWidth hScale hEnergy a b
  rwa [(integrable_and_integral_pow_centeredBridgeEnergyLaw_origin (a+b) hDegree).2] at h


theorem tendsto_leftEigenline_blockMassSecondOrder_joint_moment
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (a b : ℕ) (hDegree : a+b ≤ 2) :
    Tendsto (fun n ↦ ∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^a *
      (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).2^b
      ∂(leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) atTop
      (𝓝 ((if a+b = 0 then 1 else if a+b = 1 then 1/8 else 7/320)/(2:ℝ)^b)) := by
  have h := tendsto_leftEigenline_blockMassSecondOrder_all_joint_moments m k z hk hK hz hWidth hScale hEnergy a b
  rwa [(integrable_and_integral_pow_centeredBridgeEnergyLaw_origin (a+b) hDegree).2] at h


end NHBandPoisson
