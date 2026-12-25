module

public import NHBandPoisson.ScaledSpherePairGaussianReadout
public import NHBandPoisson.ObservationPairWithConstantLimit
public import NHBandPoisson.SphericalMaximumGumbel

/-! A common denominator that tends to one in probability does not
change the weak joint law of geometry and the two shares. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def normalizePairWithGeometry (p : (X × (ℝ × ℝ)) × ℝ) : X × (ℝ × ℝ) :=
  (p.1.1, divideCoordinatePair (p.1.2, p.2))

theorem measurable_normalizePairWithGeometry : Measurable (normalizePairWithGeometry (X := X)) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_divideCoordinatePair.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

set_option maxHeartbeats 2300000 in
theorem tendsto_normalizePairWithGeometry_of_constant_denominator
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → X × (ℝ × ℝ)} (hF : ∀ n, Measurable (F n))
    {D : ∀ n, Ω n → ℝ} (hD : ∀ n, Measurable (D n))
    {Q : ProbabilityMeasure (X × (ℝ × ℝ))}
    (hLimit : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q))
    (hFar : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {x | ε ≤ dist (D n x) 1}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) (measurable_normalizePairWithGeometry.comp ((hF n).prodMk (hD n))))
      atTop (𝓝 Q) := by
  let Z := X × (ℝ × ℝ)
  let B := Z × ℝ
  let P n (x : Ω n) := (F n x, D n x)
  have hP n : Measurable (P n) := (hF n).prodMk (hD n)
  have hFarStrict (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (D n x) 1}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hFar ε hε)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    exact Eventually.of_forall fun n ↦ measureReal_mono (fun x hx ↦ (show ε < dist (D n x) 1 from hx).le)
  let J (z : Z) := (z, (1 : ℝ))
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hJoint : Tendsto (fun n ↦ observationLaw (μ n) (hP n)) atTop (𝓝 (Q.map J)) :=
    tendsto_pairObservationLaw_of_constant_second μ hF hD Q 1 hLimit hFarStrict
  let T (p : B) : Z := (p.1.1, (p.1.2.1 / max p.2 (1 / 2), p.1.2.2 / max p.2 (1 / 2)))
  have hT : Continuous T := by
    let M (p : B) := max p.2 (1 / 2 : ℝ)
    have hM : Continuous M := continuous_snd.max continuous_const
    have hPos (p : B) : M p ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne'
    have h₂ : Continuous (fun p : B ↦ p.1.2) := continuous_snd.comp continuous_fst
    exact (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp h₂).div hM hPos).prodMk ((continuous_snd.comp h₂).div hM hPos))
  let F' n := T ∘ P n
  let G' n := normalizePairWithGeometry ∘ P n
  have hF' n : Measurable (F' n) := hT.measurable.comp (hP n)
  have hG' n : Measurable (G' n) := measurable_normalizePairWithGeometry.comp (hP n)
  have hTo : (Q.map J).map T = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((Q : Measure Z).map J).map T) = _
    rw [Measure.map_map hT.measurable hJ.measurable,
      show T ∘ J = id by
        funext z
        change (z.1, (z.2.1 / max (1 : ℝ) (1 / 2), z.2.2 / max (1 : ℝ) (1 / 2))) = z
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
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hFar (1 / 2) (by norm_num))
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    refine Eventually.of_forall fun n ↦ measureReal_mono (fun x hx ↦ ?_)
    by_contra! h
    change ¬ (1 / 2 : ℝ) ≤ dist (D n x) 1 at h
    have hD₁ : 1 / 2 ≤ D n x := by
      have hd := lt_of_not_ge h
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have he : F' n x = G' n x := by
      change ((F n x).1, ((F n x).2.1 / max (D n x) (1 / 2), (F n x).2.2 / max (D n x) (1 / 2))) =
        ((F n x).1, ((F n x).2.1 / D n x, (F n x).2.2 / D n x))
      rw [max_eq_left hD₁]
    change ε < dist (F' n x) (G' n x) at hx
    rw [he, dist_self] at hx
    exact hε.not_gt hx
  exact tendsto_observationLaw_of_dist_tendsto_zero μ hF' hG' hF'Weak hClose

end NHBandPoisson
