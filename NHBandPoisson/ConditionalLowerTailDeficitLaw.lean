module

public import NHBandPoisson.ConditionedObservationLaw
public import NHBandPoisson.ExponentialLowerTailDeficit
public import NHBandPoisson.ExponentialMaximumGumbel

/-! Conditional on a very small observation, the gap below the
cutoff in units of its square has an exponential limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem measurable_lowerTailDeficit (x : ℝ) :
    Measurable (fun y : ℝ ↦ (x-y)/x^2) :=
  (measurable_const.sub measurable_id).div_const _

def lowerTailDeficitLaw (μ : ProbabilityMeasure ℝ) (x : ℝ) : ProbabilityMeasure ℝ :=
  conditionedObservationLaw (μ : Measure ℝ) (measurable_lowerTailDeficit x) (Iic x)

theorem measureReal_lowerTailDeficitLaw_Ioi_eq_Iio_ratio (μ : ProbabilityMeasure ℝ)
    {x : ℝ} (hx : 0 < x) (hPos : 0 < (μ : Measure ℝ).real (Iic x)) (t : ℝ) :
    (lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t) =
      if 0 ≤ t then (μ : Measure ℝ).real (Iio (x-t*x^2))/(μ : Measure ℝ).real (Iic x) else 1 := by
  let P := (μ : Measure ℝ)
  let T (y : ℝ) := (x-y)/x^2
  have hNZ : P (Iic x) ≠ 0 := by
    intro h
    have he : (μ : Measure ℝ).real (Iic x) = 0 := by
      change (P (Iic x)).toReal = 0
      rw [h,ENNReal.toReal_zero]
    exact hPos.ne' he
  unfold lowerTailDeficitLaw
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNZ,
    map_measureReal_apply (measurable_lowerTailDeficit x) measurableSet_Ioi,measureReal_def,
    cond_apply measurableSet_Iic,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (P (Iic x)).toReal⁻¹*(P (Iic x ∩ T ⁻¹' Ioi t)).toReal = _
  have hX : 0 < x^2 := sq_pos_of_pos hx
  by_cases ht : 0 ≤ t
  · have he : Iic x ∩ T ⁻¹' Ioi t = Iio (x-t*x^2) := by
      ext y
      change (y ≤ x ∧ t < (x-y)/x^2) ↔ y < x-t*x^2
      rw [lt_div_iff₀ hX]
      have hn : 0 ≤ t*x^2 := mul_nonneg ht hX.le
      constructor
      · intro h; linarith [h.2]
      · intro h; exact ⟨by linarith,by linarith⟩
    rw [he,ite_eq_left ht,div_eq_inv_mul]
    rfl
  · have he : Iic x ∩ T ⁻¹' Ioi t = Iic x := by
      ext y
      change (y ≤ x ∧ t < (x-y)/x^2) ↔ y ≤ x
      refine ⟨And.left,fun hy ↦ ⟨hy,?_⟩⟩
      exact (lt_of_not_ge ht).trans_le (div_nonneg (sub_nonneg.mpr hy) hX.le)
    rw [he,ite_eq_right ht,← div_eq_inv_mul]
    exact div_self hPos.ne'

theorem measureReal_lowerTailDeficitLaw_Ioi (μ : ProbabilityMeasure ℝ)
    (hAtom : ∀ y, (μ : Measure ℝ) {y} = 0) {x : ℝ} (hx : 0 < x)
    (hPos : 0 < (μ : Measure ℝ).real (Iic x)) (t : ℝ) :
    (lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t) =
      if 0 ≤ t then (μ : Measure ℝ).real (Iic (x-t*x^2))/(μ : Measure ℝ).real (Iic x) else 1 := by
  rw [measureReal_lowerTailDeficitLaw_Ioi_eq_Iio_ratio μ hx hPos]
  have he : (μ : Measure ℝ).real (Iio (x-t*x^2)) = (μ : Measure ℝ).real (Iic (x-t*x^2)) :=
    congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic' (hAtom _)))
  rw [he]

def exponentialLowerTailDeficitLimitLaw (β : ℝ) (hβ : 0 < β) : ProbabilityMeasure ℝ :=
  ⟨expMeasure β,isProbabilityMeasure_expMeasure hβ⟩

theorem measureReal_exponentialLowerTailDeficitLimitLaw_Ioi {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    (exponentialLowerTailDeficitLimitLaw β hβ : Measure ℝ).real (Ioi t) =
      if 0 ≤ t then Real.exp (-β*t) else 1 := by
  change (expMeasure β).real (Ioi t) = _
  let _ := isProbabilityMeasure_expMeasure hβ
  rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,← cdf_eq_real,cdf_expMeasure_eq hβ]
  by_cases ht : 0 ≤ t <;> simp [ht,neg_mul]

set_option maxHeartbeats 4100000 in
theorem tendsto_lowerTailDeficitLaw_exponential (μ : ProbabilityMeasure ℝ)
    (hAtom : ∀ y, (μ : Measure ℝ) {y} = 0)
    (hPos : ∀ x > 0, 0 < (μ : Measure ℝ).real (Iic x))
    {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(μ : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(μ : Measure ℝ).real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ)) :
    Tendsto (lowerTailDeficitLaw μ) (𝓝[>] (0:ℝ)) (𝓝 (exponentialLowerTailDeficitLimitLaw β hβ)) ∧
      ∀ t ≥ 0,
        Tendsto (fun x : ℝ ↦ ((lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t)-Real.exp (-β*t))/x)
          (𝓝[>] (0:ℝ)) (𝓝 (-(β*t^2)*Real.exp (-β*t))) := by
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hLim (t : ℝ) : Tendsto (fun x : ℝ ↦ (lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t))
      (𝓝[>] (0:ℝ)) (𝓝 ((Q : Measure ℝ).real (Ioi t))) := by
    rw [show (Q : Measure ℝ).real (Ioi t) = _ from measureReal_exponentialLowerTailDeficitLimitLaw_Ioi hβ t]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht]
      have h := (tendsto_lowerTailRatio_and_firstCorrection hC hTail hSlope t).1
      refine h.congr' ?_
      filter_upwards [hX] with x hx
      exact (measureReal_lowerTailDeficitLaw_Ioi μ hAtom hx (hPos x hx) t).trans (ite_eq_left ht) |>.symm
    · rw [ite_eq_right ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hX] with x hx
      exact (measureReal_lowerTailDeficitLaw_Ioi μ hAtom hx (hPos x hx) t).trans (ite_eq_right ht) |>.symm
  constructor
  · apply tendsto_realProbabilityMeasure_of_Iic
    intro t
    have he (P : ProbabilityMeasure ℝ) :
        (P : Measure ℝ).real (Iic t) = 1-(P : Measure ℝ).real (Ioi t) := by
      rw [← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi]
    simp_rw [he]
    exact (hLim t).const_sub 1
  · intro t ht
    refine (tendsto_lowerTailRatio_and_firstCorrection hC hTail hSlope t).2.congr' ?_
    filter_upwards [hX] with x hx
    rw [measureReal_lowerTailDeficitLaw_Ioi μ hAtom hx (hPos x hx) t,ite_eq_left ht]

end NHBandPoisson
