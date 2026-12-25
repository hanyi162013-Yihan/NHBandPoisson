module

public import NHBandPoisson.ScalarNormalizedObservation

/-! A vector of denominators converging in probability to ones
preserves joint laws after coordinatewise reciprocal scaling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

def coordinatewiseReciprocalScaleObservation (p : (X × (I → Y)) × (I → ℝ)) : X × (I → Y) :=
  (p.1.1, fun j ↦ (p.2 j)⁻¹ • p.1.2 j)

theorem measurable_coordinatewiseReciprocalScaleObservation :
    Measurable (coordinatewiseReciprocalScaleObservation (I := I) (X := X) (Y := Y)) := by
  apply (measurable_fst.comp measurable_fst).prodMk
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp measurable_snd).inv.smul
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))


set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2600000 in
theorem tendsto_coordinatewiseReciprocalScaleObservation
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → X × (I → Y)} (hF : ∀ n, Measurable (F n))
    {D : ∀ n, Ω n → I → ℝ} (hD : ∀ n, Measurable (D n))
    {Q : ProbabilityMeasure (X × (I → Y))}
    (hLimit : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q))
    (hFar : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {x | ε ≤ dist (D n x) (fun _ ↦ 1)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) (measurable_coordinatewiseReciprocalScaleObservation.comp ((hF n).prodMk (hD n))))
      atTop (𝓝 Q) := by
  let Z := X × (I → Y)
  let B := Z × (I → ℝ)
  let c : I → ℝ := fun _ ↦ 1
  let P n (x : Ω n) := (F n x, D n x)
  have hP n : Measurable (P n) := (hF n).prodMk (hD n)
  have hFarStrict ε (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (D n x) c}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ measureReal_mono (fun x hx ↦ (show ε < dist (D n x) c from hx).le)) (hFar ε hε)
  let J (z : Z) := (z, c)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hJoint : Tendsto (fun n ↦ observationLaw (μ n) (hP n)) atTop (𝓝 (Q.map J)) :=
    tendsto_pairObservationLaw_of_constant_second μ hF hD Q c hLimit hFarStrict
  let M (p : B) j := max (p.2 j) (1 / 2)
  let T (p : B) : Z := (p.1.1, fun j ↦ (M p j)⁻¹ • p.1.2 j)
  have hT : Continuous T := by
    apply (continuous_fst.comp continuous_fst).prodMk
    apply continuous_pi
    intro j
    have hM : Continuous (fun p : B ↦ M p j) := ((continuous_apply j).comp continuous_snd).max continuous_const
    have hPos (p : B) : M p j ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne'
    exact (hM.inv₀ hPos).smul ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
  let F' n := T ∘ P n
  let G' n := coordinatewiseReciprocalScaleObservation ∘ P n
  have hF' n : Measurable (F' n) := hT.measurable.comp (hP n)
  have hG' n : Measurable (G' n) := measurable_coordinatewiseReciprocalScaleObservation.comp (hP n)
  have hTo : (Q.map J).map T = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((Q : Measure Z).map J).map T) = _
    rw [Measure.map_map hT.measurable hJ.measurable,
      show T ∘ J = id by
        funext z
        refine Prod.ext rfl (funext fun j ↦ ?_)
        change (max (1 : ℝ) (1 / 2))⁻¹ • z.2 j = z.2 j
        rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        simp,
      Measure.map_id]
  have hF'Weak : Tendsto (fun n ↦ observationLaw (μ n) (hF' n)) atTop (𝓝 Q) := by
    have hLift : Continuous (fun A : ProbabilityMeasure B ↦ A.map T) := ProbabilityMeasure.continuous_map hT
    have h := hLift.continuousAt.tendsto.comp hJoint
    change Tendsto (fun n ↦ (observationLaw (μ n) (hP n)).map T) atTop (𝓝 ((Q.map J).map T)) at h
    rw [hTo] at h
    have hFrom n : (observationLaw (μ n) (hP n)).map T = observationLaw (μ n) (hF' n) :=
      ProbabilityMeasure.toMeasure_injective (Measure.map_map hT.measurable (hP n))
    exact h.congr hFrom
  have hClose ε (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (F' n x) (G' n x)}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hFar (1 / 2) (by norm_num))
    refine Eventually.of_forall fun n ↦ measureReal_mono (fun x hx ↦ ?_)
    by_contra hEvent
    have h : dist (D n x) c < (1 / 2 : ℝ) := lt_of_not_ge hEvent
    have hD₁ j : 1 / 2 ≤ D n x j := by
      have hd := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp h j
      change dist (D n x j) 1 < (1 / 2 : ℝ) at hd
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have he : F' n x = G' n x := by
      refine Prod.ext rfl (funext fun j ↦ ?_)
      change (max (D n x j) (1 / 2))⁻¹ • (F n x).2 j = (D n x j)⁻¹ • (F n x).2 j
      rw [max_eq_left (hD₁ j)]
    change ε < dist (F' n x) (G' n x) at hx
    rw [he, dist_self] at hx
    exact hε.not_gt hx
  exact tendsto_observationLaw_of_dist_tendsto_zero μ hF' hG' hF'Weak hClose

end NHBandPoisson
