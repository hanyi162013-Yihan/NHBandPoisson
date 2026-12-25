module

public import NHBandPoisson.ObservationPairWithConstantLimit
public import NHBandPoisson.SphericalMaximumGumbel

/-! Scaling an observed vector by the reciprocal of a denominator
converging in probability to one preserves a weak joint law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

def reciprocalScaleObservation (p : (X × Y) × ℝ) : X × Y :=
  (p.1.1, p.2⁻¹ • p.1.2)

theorem measurable_reciprocalScaleObservation : Measurable (reciprocalScaleObservation (X := X) (Y := Y)) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_snd.inv.smul (measurable_snd.comp measurable_fst))

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2300000 in
theorem tendsto_reciprocalScaleObservation_of_denominator_one
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → X × Y} (hF : ∀ n, Measurable (F n))
    {D : ∀ n, Ω n → ℝ} (hD : ∀ n, Measurable (D n))
    {Q : ProbabilityMeasure (X × Y)}
    (hLimit : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q))
    (hFar : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {x | ε ≤ dist (D n x) 1}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) (measurable_reciprocalScaleObservation.comp ((hF n).prodMk (hD n))))
      atTop (𝓝 Q) := by
  let Z := X × Y
  let B := Z × ℝ
  let P n (x : Ω n) := (F n x, D n x)
  have hP n : Measurable (P n) := (hF n).prodMk (hD n)
  have hFarStrict ε (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (D n x) 1}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ measureReal_mono (fun x hx ↦ (show ε < dist (D n x) 1 from hx).le)) (hFar ε hε)
  let J (z : Z) := (z, (1 : ℝ))
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hJoint : Tendsto (fun n ↦ observationLaw (μ n) (hP n)) atTop (𝓝 (Q.map J)) :=
    tendsto_pairObservationLaw_of_constant_second μ hF hD Q 1 hLimit hFarStrict
  let R (p : B) : ℝ := max p.2 (1 / 2)
  let T (p : B) : Z := (p.1.1, (R p)⁻¹ • p.1.2)
  have hR : Continuous R := continuous_snd.max continuous_const
  have hPos (p : B) : R p ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne'
  have hT : Continuous T := (continuous_fst.comp continuous_fst).prodMk
    ((hR.inv₀ hPos).smul (continuous_snd.comp continuous_fst))
  let F' n := T ∘ P n
  let G' n := reciprocalScaleObservation ∘ P n
  have hF' n : Measurable (F' n) := hT.measurable.comp (hP n)
  have hG' n : Measurable (G' n) := measurable_reciprocalScaleObservation.comp (hP n)
  have hTo : (Q.map J).map T = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((Q : Measure Z).map J).map T) = _
    rw [Measure.map_map hT.measurable hJ.measurable,
      show T ∘ J = id by
        funext z
        change (z.1, (max (1 : ℝ) (1 / 2))⁻¹ • z.2) = z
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
    have h : dist (D n x) 1 < (1 / 2 : ℝ) := lt_of_not_ge hEvent
    have hD₁ : 1 / 2 ≤ D n x := by
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    have he : F' n x = G' n x := by
      change ((F n x).1, (max (D n x) (1 / 2))⁻¹ • (F n x).2) =
        ((F n x).1, (D n x)⁻¹ • (F n x).2)
      rw [max_eq_left hD₁]
    change ε < dist (F' n x) (G' n x) at hx
    rw [he, dist_self] at hx
    exact hε.not_gt hx
  exact tendsto_observationLaw_of_dist_tendsto_zero μ hF' hG' hF'Weak hClose

end NHBandPoisson
