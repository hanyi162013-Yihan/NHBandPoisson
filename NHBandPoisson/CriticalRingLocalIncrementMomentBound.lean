module

public import NHBandPoisson.CriticalRingCircleMassTangent
public import NHBandPoisson.CriticalRingMassIncrementBound

/-! All absolute moments of the square-root-rescaled increments
are uniformly bounded on a stationary limiting circle. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem exists_uniform_integral_circleMassRescaledIncrement_pow_le
    (p : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ t : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate t) = R.map ringPeriodicPath) :
    let P := (R.map ringPeriodicPath : Measure Profile)
    ∃ M > (0:ℝ), ∀ (t : UnitAddCircle) {h : ℝ}, 0 < |h| → |h| < 1 →
      Integrable (fun f ↦ |circleMassRescaledIncrement t h f|^p) P ∧
        (∫ f, |circleMassRescaledIncrement t h f|^p ∂P) ≤ M := by
  intro P
  obtain ⟨M,hM,hMoment⟩ := exists_uniform_integral_abs_massIncrement_pow_le_of_reference_comparison p ha hC R hComp
  refine ⟨M,hM,?_⟩
  intro t h h₀ h₁
  let q := |h|
  let u : unitInterval := ⟨q,h₀.le,h₁.le⟩
  let r := Real.sqrt q
  let F (f : Profile) := |circleMassRescaledIncrement 0 q f|^p
  let G (f : C(unitInterval, ℝ)) := |f u-f 0|^p/r^p
  let μ := (R : Measure C(unitInterval, ℝ))
  have hr : 0 < r := Real.sqrt_pos.mpr h₀
  have hF : Continuous F := (continuous_circleMassRescaledIncrement 0 q).abs.fun_pow p
  have hA := continuous_ringPeriodicPath.measurable
  obtain ⟨hI,hB⟩ := hMoment u 0
  have hDist : dist u 0 = q := by
    change |q-0| = q
    exact (by rw [sub_zero,abs_of_nonneg h₀.le])
  rw [hDist] at hB
  have hEq : F ∘ ringPeriodicPath =ᵐ[μ] G := by
    filter_upwards [hLoop] with f hf
    have hZ := ringPeriodicPath_apply_coe_of_loop f hf (0:unitInterval)
    rw [show (((0:unitInterval):ℝ):UnitAddCircle) = 0 from AddCircle.coe_zero (1:ℝ)] at hZ
    have hU := ringPeriodicPath_apply_coe_of_loop f hf u
    change |(ringPeriodicPath f (0+(q:UnitAddCircle))-ringPeriodicPath f 0)/(Real.sqrt |q|)|^p = _
    rw [zero_add,hZ,show ringPeriodicPath f (q:UnitAddCircle) = f u from hU,
      abs_of_nonneg h₀.le,abs_div,abs_of_pos hr,div_pow]
  have hInt : Integrable F P := by
    change Integrable F (μ.map ringPeriodicPath)
    exact (integrable_map_measure hF.measurable.aestronglyMeasurable hA.aemeasurable).mpr
      ((hI.div_const (r^p)).congr hEq.symm)
  have hBound : (∫ f, F f ∂P) ≤ M := by
    change (∫ f, F f ∂μ.map ringPeriodicPath) ≤ M
    rw [integral_map hA.aemeasurable hF.measurable.aestronglyMeasurable]
    change (∫ f, (F ∘ ringPeriodicPath) f ∂μ) ≤ M
    rw [integral_congr_ae hEq]
    change (∫ f, |f u-f 0|^p/r^p ∂μ) ≤ M
    rw [integral_div,div_le_iff₀ (pow_pos hr _)]
    exact hB
  let b := if 0 ≤ h then t else t+(h:UnitAddCircle)
  let S := circleMassTranslate b
  have hS := (continuous_circleMassTranslate b).measurable
  have hPres : P.map S = P := congrArg ProbabilityMeasure.toMeasure (hStat b)
  have hRead (f : Profile) : F (S f) = |circleMassRescaledIncrement t h f|^p := by
    unfold F circleMassRescaledIncrement
    change |(f ((0+(q:UnitAddCircle))+b)-f (0+b))/(Real.sqrt |q|)|^p =
      |(f (t+(h:UnitAddCircle))-f t)/(Real.sqrt |h|)|^p
    rw [zero_add,zero_add,abs_of_nonneg h₀.le]
    by_cases hh : 0 ≤ h
    · rw [show b=t by simp [b,hh],show q=h from abs_of_nonneg hh,abs_of_nonneg hh,add_comm (h:UnitAddCircle) t]
    · have hh' : h < 0 := lt_of_not_ge hh
      have hb : b=t+(h:UnitAddCircle) := by simp [b,hh]
      have he : (q:UnitAddCircle)+b = t := by
        rw [hb,show q = -h from abs_of_neg hh',AddCircle.coe_neg]
        abel
      rw [he,hb]
      congr 1
      rw [← neg_sub,neg_div,abs_neg]
  refine ⟨((hPres.symm ▸ hInt).comp_measurable hS).congr (ae_of_all _ hRead),?_⟩
  simp_rw [← hRead]
  rw [← integral_map hS.aemeasurable hF.measurable.aestronglyMeasurable,hPres]
  exact hBound

end NHBandPoisson
