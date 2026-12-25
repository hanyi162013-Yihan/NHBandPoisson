module

public import NHBandPoisson.ScaledSpherePairGaussianReadout
public import NHBandPoisson.SphericalEntropyPowerFluctuations

/-! For any sequence of two unit directions with convergent squared
inner product, the two scaled shares in one Haar row converge to
the squared moduli of a correlated circular Gaussian pair. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate Topology

namespace NHBandPoisson

def gaussianSquaredOverlapPairLaw (r : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  observationLaw (circularGaussianPair (1 / 2)) (continuous_gaussianPairSquaredOverlapProjection r).measurable

theorem continuous_gaussianSquaredOverlapPairLaw : Continuous gaussianSquaredOverlapPairLaw := by
  apply continuous_iff_seqContinuous.mpr
  intro rn r hr
  exact tendsto_observationLaw_of_ae_tendsto (circularGaussianPair (1 / 2))
    (fun n ↦ (continuous_gaussianPairSquaredOverlapProjection (rn n)).measurable)
    ((continuous_gaussianPairSquaredOverlapProjection r).measurable)
    (ae_of_all _ fun z ↦ (continuous_gaussianPairSquaredOverlapProjection_parameter z).continuousAt.tendsto.comp hr)

def scaledUnitaryCoordinateSharePairLaw (n : ℕ) (v w : Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    ProbabilityMeasure (ℝ × ℝ) :=
  observationLaw (complexUnitaryHaar (Fin (n + 2))) (measurable_scaledUnitaryCoordinateSharePair n v w i)

set_option maxHeartbeats 2400000 in
theorem tendsto_scaledUnitaryCoordinateSharePairLaw
    (v w : ∀ n : ℕ, Fin (n + 2) → ℂ) (hv : ∀ n, directionLengthSq (v n) = 1)
    (hw : ∀ n, directionLengthSq (w n) = 1) (i : ∀ n : ℕ, Fin (n + 2)) {r : ℝ}
    (hr : Tendsto (fun n ↦ ‖∑ j, conj (v n j) * w n j‖ ^ 2) atTop (𝓝 r)) :
    Tendsto (fun n ↦ scaledUnitaryCoordinateSharePairLaw n (v n) (w n) (i n)) atTop
      (𝓝 (gaussianSquaredOverlapPairLaw r)) := by
  choose a hA hA₀ hMap using fun n ↦ exists_map_scaledUnitaryCoordinateSharePair_eq_gaussian n (w := w n) (hv n) (i n)
  let μ n := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))
  let N n := sphereCoordinateProjectionSharePair (a n)
  let D n := gaussianDirectionAverage (W := n + 2)
  have hN n : Measurable (N n) := (continuous_sphereCoordinateProjectionSharePair (a n)).measurable
  have hD n : Measurable (D n) := measurable_gaussianDirectionAverage _
  have hNum n : observationLaw (μ n) (hN n) = gaussianSquaredOverlapPairLaw (‖∑ j, conj (v n j) * w n j‖ ^ 2) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n).map (N n) = _
    rw [map_circularGaussian_pi_squaredProjectionSharePair n (1 / 2) ((hA n).trans (hw n)), hA₀ n]
    rfl
  have hNumT : Tendsto (fun n ↦ observationLaw (μ n) (hN n)) atTop (𝓝 (gaussianSquaredOverlapPairLaw r)) := by
    exact (continuous_gaussianSquaredOverlapPairLaw.continuousAt.tendsto.comp hr).congr fun n ↦ (hNum n).symm
  have hFar (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε ≤ dist (D n x) 1}) atTop (𝓝 0) :=
    (tendsto_real_gaussianDirectionAverage_far hε).comp (tendsto_add_atTop_nat 2)
  have hFarStrict (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (D n x) 1}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hFar ε hε)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    exact Eventually.of_forall fun n ↦ measureReal_mono (fun x hx ↦ (show ε < dist (D n x) 1 from hx).le)
  let P n (x : Fin (n + 2) → ℂ) := (N n x, D n x)
  have hP n : Measurable (P n) := (hN n).prodMk (hD n)
  let J (z : ℝ × ℝ) := (z, (1 : ℝ))
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hJoint : Tendsto (fun n ↦ observationLaw (μ n) (hP n)) atTop (𝓝 ((gaussianSquaredOverlapPairLaw r).map J)) :=
    tendsto_pairObservationLaw_of_constant_second μ hN hD (gaussianSquaredOverlapPairLaw r) 1 hNumT hFarStrict
  let T (p : (ℝ × ℝ) × ℝ) := (p.1.1 / max p.2 (1 / 2), p.1.2 / max p.2 (1 / 2))
  have hT : Continuous T := by
    have hD₀ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ max p.2 (1 / 2)) := continuous_snd.max continuous_const
    have hPos (p : (ℝ × ℝ) × ℝ) : max p.2 (1 / 2 : ℝ) ≠ 0 :=
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne'
    exact ((continuous_fst.comp continuous_fst).div hD₀ hPos).prodMk
      ((continuous_snd.comp continuous_fst).div hD₀ hPos)
  let F n := T ∘ P n
  let G n := divideCoordinatePair ∘ P n
  have hF n : Measurable (F n) := hT.measurable.comp (hP n)
  have hG n : Measurable (G n) := measurable_divideCoordinatePair.comp (hP n)
  have hLift : Continuous (fun Q : ProbabilityMeasure ((ℝ × ℝ) × ℝ) ↦ Q.map T) :=
    ProbabilityMeasure.continuous_map hT
  have hFrom n : (observationLaw (μ n) (hP n)).map T = observationLaw (μ n) (hF n) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map hT.measurable (hP n))
  have hTo : ((gaussianSquaredOverlapPairLaw r).map J).map T = gaussianSquaredOverlapPairLaw r := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((gaussianSquaredOverlapPairLaw r : Measure (ℝ × ℝ)).map J).map T) = _
    rw [Measure.map_map hT.measurable hJ.measurable,
      show T ∘ J = id by
        funext z
        change (z.1 / max (1 : ℝ) (1 / 2), z.2 / max (1 : ℝ) (1 / 2)) = z
        rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        simp,
      Measure.map_id]
  have hFWeak : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 (gaussianSquaredOverlapPairLaw r)) := by
    have h := hLift.continuousAt.tendsto.comp hJoint
    change Tendsto (fun n ↦ (observationLaw (μ n) (hP n)).map T) atTop
      (𝓝 (((gaussianSquaredOverlapPairLaw r).map J).map T)) at h
    rw [hTo] at h
    exact h.congr hFrom
  have hClose ε (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x) (G n x)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hFar (1 / 2) (by norm_num))
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    refine Eventually.of_forall fun n ↦ measureReal_mono (fun x hx ↦ ?_)
    by_contra! h
    change ¬ (1 / 2 : ℝ) ≤ dist (D n x) 1 at h
    have hD₁ : 1 / 2 ≤ D n x := by
      have hd := lt_of_not_ge h
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have he : F n x = G n x := by
      change ((N n x).1 / max (D n x) (1 / 2), (N n x).2 / max (D n x) (1 / 2)) =
        ((N n x).1 / D n x, (N n x).2 / D n x)
      rw [max_eq_left hD₁]
    change ε < dist (F n x) (G n x) at hx
    rw [he, dist_self] at hx
    exact hε.not_gt hx
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hFWeak hClose
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  exact (hMap n).symm

end NHBandPoisson
