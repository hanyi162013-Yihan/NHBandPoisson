module

public import NHBandPoisson.CriticalRingExpectedMassRotation
public import NHBandPoisson.CriticalRingMassMoments
public import NHBandPoisson.GroupedPowerCovarianceSupport

/-! The mean profile in each stationary critical limit is
identically one around the ring. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ae_ringWindowScaledMassProbability_one_eq_zero {W : ℕ}
    (k : ℕ) (left : Bool) (U : Set ℂ) :
    ∀ᵐ f ∂(ringWindowScaledMassProbability (W := W) k left U : Measure C(unitInterval, ℝ)),
      f 1 = f 0 := by
  let F := markedRingScaledBlockMassReadout (W := W) k
  let a := Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ))
  let f₀ := ringScaledBlockMassPath (k+1) a 0
  let ρ := ringWindowMarkIntensity left U F
  have hF := measurable_markedRingScaledBlockMassReadout W k
  have hS : MeasurableSet {f : C(unitInterval, ℝ) | f 1 = f 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _)
  change ∀ᵐ f ∂normalizeMeasureOr (Measure.dirac f₀) ρ, f 1 = f 0
  unfold normalizeMeasureOr
  by_cases h : ρ univ = 0
  · rw [ite_eq_left h,ae_dirac_eq]
    show f₀ 1 = f₀ 0
    simp [f₀,ringScaledBlockMassPath,exponentialPath_apply]
  · rw [ite_eq_right h,ProbabilityTheory.cond,Measure.restrict_univ]
    apply Measure.ae_smul_measure ?_ _
    change ∀ᵐ f ∂((orientedRingEigenpairCountingMeasure W (k+1) left).restrict
      (U ×ˢ univ)).map (F ∘ Prod.snd), f ∈ {f : C(unitInterval, ℝ) | f 1 = f 0}
    exact (ae_map_iff (hF.comp measurable_snd).aemeasurable hS).mpr
      (ae_of_all _ fun p ↦ markedRingScaledBlockMassReadout_one_eq_zero p.2)

theorem ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero
    (m k : ℕ → ℕ) (left : Bool) (U : ℕ → Set ℂ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0 := by
  let S : Set C(unitInterval, ℝ) := {f | f 1 = f 0}
  have hS : IsClosed S := isClosed_eq (continuous_eval_const _) (continuous_eval_const _)
  exact ae_mem_closed_of_tendsto_probabilityMeasure hS hWeak
    (fun n ↦ ae_ringWindowScaledMassProbability_one_eq_zero (k n) left (U n))

theorem ae_unitIntervalPathMean_eq_one_of_ac_normalizedBridge
    (a : ℝ) {R : Measure C(unitInterval, ℝ)}
    (hR : R ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂R, unitIntervalPathMean f = 1 := by
  have hS : MeasurableSet {f : C(unitInterval, ℝ) | unitIntervalPathMean f = 1} :=
    measurableSet_eq_fun unitIntervalPathMean.continuous.measurable measurable_const
  apply hR.ae_le
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable hS).mpr
    (ae_of_all _ (unitIntervalPathMean_normalizedExponentialPath a))

theorem measure_map_eval_eq_of_circleEval_stationary
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, R.map (ringPeriodicPathEvalFamily (fun _ : Unit ↦ u)) =
      R.map (ringPeriodicPathEvalFamily (fun _ : Unit ↦ 0))) (t : unitInterval) :
    (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0) := by
  let μ := (R : Measure C(unitInterval, ℝ))
  let D (u : UnitAddCircle) := ringPeriodicPathEvalFamily (fun _ : Unit ↦ u)
  let H (x : Unit → ℝ) := x ()
  have hH : Measurable H := measurable_pi_apply _
  have hM (u : UnitAddCircle) : Measurable (D u) := (continuous_ringPeriodicPathEvalFamily _).measurable
  have hObs (u : UnitAddCircle) :
      μ.map (fun f ↦ ringPeriodicPathEval f u) = μ.map (fun f ↦ ringPeriodicPathEval f 0) := by
    change μ.map (H ∘ D u) = μ.map (H ∘ D 0)
    rw [← Measure.map_map hH (hM u),← Measure.map_map hH (hM 0)]
    have he := congrArg ProbabilityMeasure.toMeasure (hStat u)
    simp only [ProbabilityMeasure.toMeasure_map] at he
    exact congrArg (fun ν : Measure (Unit → ℝ) ↦ ν.map H) he
  have hZero (f : C(unitInterval, ℝ)) : ringPeriodicPathEval f 0 = f 0 := by
    have h : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
    have he : (⟨0,⟨h.1,h.2.le⟩⟩ : unitInterval) = 0 := Subtype.ext rfl
    simpa only [AddCircle.coe_zero,mul_zero,zero_mul,sub_zero,he] using ringPeriodicPathEval_coe (f := f) h
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · have hT : (t:ℝ) ∈ Ico 0 1 := ⟨t.property.1,ht⟩
    calc
      _ = μ.map (fun f ↦ ringPeriodicPathEval f ((t:ℝ):UnitAddCircle)) := by
        apply Measure.map_congr
        filter_upwards [hLoop] with f hf
        rw [ringPeriodicPathEval_coe hT,hf,sub_self,mul_zero,sub_zero]
      _ = μ.map (fun f ↦ ringPeriodicPathEval f 0) := hObs _
      _ = _ := Measure.map_congr (ae_of_all _ hZero)
  · rw [show t = 1 from Subtype.ext ht]
    exact Measure.map_congr hLoop

theorem integral_eval_eq_one_of_circleEval_stationary
    (R : ProbabilityMeasure C(unitInterval, ℝ)) (hI : Integrable id (R : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hMean : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), unitIntervalPathMean f = 1)
    (hStat : ∀ u : UnitAddCircle, R.map (ringPeriodicPathEvalFamily (fun _ : Unit ↦ u)) =
      R.map (ringPeriodicPathEvalFamily (fun _ : Unit ↦ 0))) (t : unitInterval) :
    (∫ f, f t ∂(R : Measure C(unitInterval, ℝ))) = 1 := by
  let μ := (R : Measure C(unitInterval, ℝ))
  have hEqual (s : unitInterval) : (∫ f, f s ∂μ) = ∫ f, f 0 ∂μ := by
    calc
      _ = ∫ x, x ∂μ.map (fun (f : C(unitInterval, ℝ)) ↦ f s) :=
        (integral_map (ContinuousMap.measurable_eval s).aemeasurable continuous_id.aestronglyMeasurable).symm
      _ = ∫ x, x ∂μ.map (fun (f : C(unitInterval, ℝ)) ↦ f 0) := by
        rw [measure_map_eval_eq_of_circleEval_stationary R hLoop hStat s]
      _ = _ := integral_map (ContinuousMap.measurable_eval (0:unitInterval)).aemeasurable
        continuous_id.aestronglyMeasurable
  let c := ∫ f, f 0 ∂μ
  let g := ∫ f, f ∂μ
  have hID : Integrable (fun f : C(unitInterval, ℝ) ↦ f) μ := hI
  have hBar : g = c • (1:C(unitInterval, ℝ)) := by
    ext s
    rw [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    change (ContinuousMap.evalCLM ℝ s) g = c
    unfold g
    rw [← (ContinuousMap.evalCLM ℝ s).integral_comp_comm hID]
    exact hEqual s
  have hOne : unitIntervalPathMean g = 1 := by
    unfold g
    rw [← unitIntervalPathMean.integral_comp_comm hID]
    calc
      _ = ∫ _ : C(unitInterval, ℝ), (1:ℝ) ∂μ := integral_congr_ae hMean
      _ = 1 := by simp
  rw [hBar,map_smul,unitIntervalPathMean_one,smul_eq_mul,mul_one] at hOne
  exact (hEqual t).trans hOne

theorem integral_eval_ringWindowScaledMassProbability_weakLimit_eq_one
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
      (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real S))
    (t : unitInterval) : (∫ f, f t ∂(R : Measure C(unitInterval, ℝ))) = 1 := by
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 1).1
  have hI : Integrable id (R : Measure C(unitInterval, ℝ)) :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).mp (by simpa only [pow_one,id_eq] using hN)
  apply integral_eval_eq_one_of_circleEval_stationary R hI
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak)
    (ae_unitIntervalPathMean_eq_one_of_ac_normalizedBridge a (absolutelyContinuous_of_measureReal_le_sqrt hComp))
  intro u
  simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
    m k hk hK left U hU hBulk hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) u

end NHBandPoisson
