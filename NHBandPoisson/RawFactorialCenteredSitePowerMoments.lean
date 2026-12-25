module

public import NHBandPoisson.FlatProfilePowerBias

/-! If the square-root dimension times the squared block-profile
flatness vanishes, the profile correction to the factorial centering
can also be omitted. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {L : ℕ}

def dimensionScaledRawFactorialCenteredSitePowerMoment (p : I → ℕ) (n : ℕ)
    (P : BandMatrix (n + 1) L) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
    (dimensionNormalizedMarkedSitePowerMoment (p i) P - ((p i).factorial : ℝ)))

theorem measurable_dimensionScaledRawFactorialCenteredSitePowerMoment (p : I → ℕ) (n : ℕ) :
    Measurable (dimensionScaledRawFactorialCenteredSitePowerMoment (L := L) p n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  exact ((measurable_dimensionNormalizedMarkedSitePowerMoment (p i)).sub_const _).const_mul _

set_option maxHeartbeats 2300000 in
theorem tendsto_rawFactorialCenteredSitePowerMomentJointLaw_of_profileBias {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    (hMass : ∀ n, ∀ᵐ e ∂(M n : Measure (EigenpairMark (N n + 1) (L n))),
      (∑ b, markedBlockMass e.2 b) = 1)
    (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hηSmall : ∀ᶠ n in atTop, η n ≤ 1)
    (hηScale : Tendsto (fun n ↦ Real.sqrt ((((N n + 1) * L n : ℕ) : ℝ)) * η n ^ 2) atTop (𝓝 0))
    (hFlat : Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
      {e | ∃ b, η n < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0))
    {H : ProbabilityMeasure (X × EuclideanSpace ℝ I)}
    (hWeak : Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_dimensionScaledFactorialCenteredSitePowerMoment p (N n)).comp measurable_snd)))
      atTop (𝓝 H)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledRawFactorialCenteredSitePowerMoment p (N n)).comp measurable_snd))) atTop (𝓝 H) := by
  let Ω n := EigenpairMark (N n + 1) (L n)
  let μ n := (M n : Measure (Ω n))
  let F n (e : Ω n) :=
    (R n (spectralAndBlockMasses e), dimensionScaledFactorialCenteredSitePowerMoment p (N n) e.2)
  let G n (e : Ω n) :=
    (R n (spectralAndBlockMasses e), dimensionScaledRawFactorialCenteredSitePowerMoment p (N n) e.2)
  have hF n : Measurable (F n) := ((hR n).comp measurable_spectralAndBlockMasses).prodMk
    ((measurable_dimensionScaledFactorialCenteredSitePowerMoment p (N n)).comp measurable_snd)
  have hG n : Measurable (G n) := ((hR n).comp measurable_spectralAndBlockMasses).prodMk
    ((measurable_dimensionScaledRawFactorialCenteredSitePowerMoment p (N n)).comp measurable_snd)
  choose C hC hBound using fun i : I ↦ exists_relativeBlockPowerAverage_quadratic_bound (p i)
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hWeak
  intro ε hε
  let s n := Real.sqrt ((((N n + 1) * L n : ℕ) : ℝ))
  let D n i := s n * ((p i).factorial : ℝ) * (C i * η n ^ 2)
  let B n := ∑ i, (D n i) ^ 2
  have hB : Tendsto B atTop (𝓝 0) := by
    have hT (i : I) : Tendsto (fun n ↦ D n i) atTop (𝓝 0) := by
      have h := hηScale.const_mul (((p i).factorial : ℝ) * C i)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      dsimp [D, s]
      ring
    simpa only [Finset.sum_const_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ (hT i).pow 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hFlat
  filter_upwards [hηSmall, hB.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hηn hn
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hMass n] with e he hFar
  by_contra hBad
  have hFlat' b : |(L n : ℝ) * markedBlockMass e.2 b - 1| ≤ η n :=
    le_of_not_gt fun h ↦ hBad ⟨b, h⟩
  have hDiff (i : I) : ((F n e).2 - (G n e).2) i =
      -(s n * ((p i).factorial : ℝ) * (relativeBlockPowerAverage (p i) (markedBlockMass e.2) - 1)) := by
    change s n * (dimensionNormalizedMarkedSitePowerMoment (p i) e.2 -
      relativeBlockPowerAverage (p i) (markedBlockMass e.2) * ((p i).factorial : ℝ)) -
      s n * (dimensionNormalizedMarkedSitePowerMoment (p i) e.2 - ((p i).factorial : ℝ)) = _
    ring
  have hSq : dist (F n e) (G n e) ^ 2 ≤ B n := by
    rw [Prod.dist_eq, show dist (F n e).1 (G n e).1 = 0 from dist_self _, max_eq_right dist_nonneg,
      dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    unfold B
    apply Finset.sum_le_sum
    intro i _
    have hA := hBound i (hL n) he (hη n) hηn hFlat'
    rw [hDiff, neg_sq]
    have hI := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hA 2) (sq_nonneg (s n * ((p i).factorial : ℝ)))
    simpa only [D, mul_pow, sq_abs] using hI
  have hNear : dist (F n e) (G n e) ≤ ε :=
    (sq_le_sq₀ dist_nonneg hε.le).mp (hSq.trans hn.le)
  exact (not_lt_of_ge hNear) hFar

end NHBandPoisson
