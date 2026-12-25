module

public import NHBandPoisson.CriticalRingExpectedMassRotation
public import Mathlib.MeasureTheory.Constructions.Projective

/-! The stationary finite-dimensional limits determine a
translation-invariant probability measure on continuous circle profiles. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

def ringPeriodicPath (f : C(unitInterval, ℝ)) : C(UnitAddCircle, ℝ) :=
  ⟨ringPeriodicPathEval f,continuous_ringPeriodicPathEval f⟩

theorem lipschitz_ringPeriodicPath : LipschitzWith (3:ℝ≥0) ringPeriodicPath := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  exact (ContinuousMap.dist_le (by positivity)).mpr
    (dist_ringPeriodicPathEval_le f g)

theorem continuous_ringPeriodicPath : Continuous ringPeriodicPath := lipschitz_ringPeriodicPath.continuous

theorem ringPeriodicPath_zero : ringPeriodicPath 0 = 0 := by
  ext t
  let v : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 t
  have hv : (v:ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using v.property
  have he : ((v:ℝ):UnitAddCircle) = t := AddCircle.coe_equivIco
  change ringPeriodicPathEval 0 t = 0
  rw [← he,ringPeriodicPathEval_coe hv]
  simp

theorem norm_ringPeriodicPath_le (f : C(unitInterval, ℝ)) : ‖ringPeriodicPath f‖ ≤ 3*‖f‖ := by
  have h := lipschitz_ringPeriodicPath.dist_le_mul f 0
  rwa [ringPeriodicPath_zero,dist_zero_right,dist_zero_right] at h

def circleMassTranslate (a : UnitAddCircle) (f : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℝ) :=
  f.comp ⟨fun x ↦ x+a,continuous_id.add continuous_const⟩

theorem continuous_circleMassTranslate (a : UnitAddCircle) : Continuous (circleMassTranslate a) := by
  apply (show LipschitzWith (1:ℝ≥0) (circleMassTranslate a) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul]
  exact (ContinuousMap.dist_le dist_nonneg).mpr fun u ↦
    (ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist f g)) (u+a)

theorem measure_eq_of_finite_circle_evals
    (μ ν : Measure C(UnitAddCircle, ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ {I : Type} [Fintype I] (u : I → UnitAddCircle),
      μ.map (fun f i ↦ f (u i)) = ν.map (fun f i ↦ f (u i))) : μ = ν := by
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense UnitAddCircle
  let _ : Countable D := hD.to_subtype
  let E (f : C(UnitAddCircle, ℝ)) (i : D) := f i.1
  have hE : Continuous E := continuous_pi fun i ↦ continuous_eval_const i.1
  have hEI : Injective E := by
    intro f g he
    ext u
    exact congrFun (Continuous.ext_on hDense f.continuous g.continuous
      (fun x hx ↦ congrFun he ⟨x,hx⟩)) u
  have hEmb : MeasurableEmbedding E := hE.measurableEmbedding hEI
  let P (I : Finset D) : Measure (I → ℝ) := (μ.map E).map I.restrict
  let _ (I : Finset D) : IsFiniteMeasure (P I) := by unfold P; infer_instance
  apply hEmb.map_injective
  apply IsProjectiveLimit.unique (P := P)
  · exact fun _ ↦ rfl
  · intro I
    have hI : Measurable (I.restrict : (D → ℝ) → I → ℝ) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    unfold P
    rw [Measure.map_map hI hEmb.measurable,Measure.map_map hI hEmb.measurable]
    exact (h (fun i : I ↦ (i.1:D).1)).symm

theorem ringPeriodicPathLaw_map_translate_of_stationary_evals
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (h : ∀ {I : Type} [Fintype I] (u : I → UnitAddCircle) (a : UnitAddCircle),
      R.map (ringPeriodicPathEvalFamily (fun i ↦ u i+a)) = R.map (ringPeriodicPathEvalFamily u))
    (a : UnitAddCircle) :
    ((R.map ringPeriodicPath).map (circleMassTranslate a)) = R.map ringPeriodicPath := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := ((R : Measure C(unitInterval, ℝ)).map ringPeriodicPath).map (circleMassTranslate a)
  let ν := (R : Measure C(unitInterval, ℝ)).map ringPeriodicPath
  change μ = ν
  let : IsFiniteMeasure μ := by unfold μ; infer_instance
  let : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hP : Measurable ringPeriodicPath := continuous_ringPeriodicPath.measurable
  have hT : Measurable (circleMassTranslate a) := (continuous_circleMassTranslate a).measurable
  apply measure_eq_of_finite_circle_evals
  intro I _ u
  let F (g : C(UnitAddCircle, ℝ)) (i : I) := g (u i)
  have hF : Measurable F := measurable_pi_iff.mpr fun _ ↦ ContinuousMap.measurable_eval _
  change μ.map F = ν.map F
  unfold μ ν
  rw [Measure.map_map hF hT,Measure.map_map (hF.comp hT) hP,Measure.map_map hF hP]
  exact congrArg ProbabilityMeasure.toMeasure (h u a)

theorem ringWindowScaledMassProbability_weakLimit_circleLaw_translate
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (a : UnitAddCircle) :
    ((R.map ringPeriodicPath).map (circleMassTranslate a)) = R.map ringPeriodicPath :=
  ringPeriodicPathLaw_map_translate_of_stationary_evals R
    (fun u a ↦ ringWindowScaledMassProbability_weakLimit_circleEval_shift
      m k hk hK left U hU hBulk hCount hWeak u a) a

end NHBandPoisson
