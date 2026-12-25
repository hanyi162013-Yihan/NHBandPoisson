module

public import NHBandPoisson.DimensionScaledSitePowerMomentLimit

/-! At the dimension scale the exact spherical mean can be replaced by
the corresponding factorial, with the profile correction retained. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {L : ℕ}

def dimensionScaledFactorialCenteredSitePowerMoment (p : I → ℕ) (n : ℕ)
    (P : BandMatrix (n + 1) L) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
    (dimensionNormalizedMarkedSitePowerMoment (p i) P -
      relativeBlockPowerAverage (p i) (markedBlockMass P) * ((p i).factorial : ℝ)))

theorem measurable_dimensionScaledFactorialCenteredSitePowerMoment (p : I → ℕ) (n : ℕ) :
    Measurable (dimensionScaledFactorialCenteredSitePowerMoment (L := L) p n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  have hM : Measurable (markedBlockMass (W := n + 1) (ℓ := L)) :=
    Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable
  exact ((measurable_dimensionNormalizedMarkedSitePowerMoment (p i)).sub
    (((measurable_relativeBlockPowerAverage (p i)).comp hM).mul_const _)).const_mul _

theorem relativeBlockPowerAverage_bounds_of_flat {m : Fin L → ℝ} (hL : 0 < L)
    (hFlat : ∀ b, |(L : ℝ) * m b - 1| ≤ 1) (k : ℕ) :
    0 ≤ relativeBlockPowerAverage k m ∧ relativeBlockPowerAverage k m ≤ (2 : ℝ) ^ k := by
  have hBounds (b : Fin L) : 0 ≤ (L : ℝ) * m b ∧ (L : ℝ) * m b ≤ 2 := by
    have h := abs_le.mp (hFlat b)
    constructor <;> linarith only [h.1, h.2]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold relativeBlockPowerAverage
  refine ⟨div_nonneg (Finset.sum_nonneg fun b _ ↦ pow_nonneg (hBounds b).1 _) hL'.le, ?_⟩
  rw [div_le_iff₀ hL']
  calc
    _ ≤ ∑ _b : Fin L, (2 : ℝ) ^ k :=
      Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (hBounds b).1 (hBounds b).2 k
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 2100000 in
theorem tendsto_factorialCenteredSitePowerMomentJointLaw_of_dimensionLimit {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    (hShift : ∀ i, Tendsto (fun n ↦ Real.sqrt ((((N n + 1) * L n : ℕ) : ℝ)) *
        (sphericalPowerMomentMean (N n) (p i) - ((p i).factorial : ℝ))) atTop (𝓝 0))
    (hFlat : Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
      {e | ∃ b, 1 < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0))
    {H : ProbabilityMeasure (X × EuclideanSpace ℝ I)}
    (hWeak : Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_dimensionScaledSitePowerMomentFluctuation p (N n)).comp measurable_snd)))
      atTop (𝓝 H)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledFactorialCenteredSitePowerMoment p (N n)).comp measurable_snd))) atTop (𝓝 H) := by
  let Ω n := EigenpairMark (N n + 1) (L n)
  let μ n := (M n : Measure (Ω n))
  let F n (e : Ω n) := (R n (spectralAndBlockMasses e), dimensionScaledSitePowerMomentFluctuation p (N n) e.2)
  let G n (e : Ω n) := (R n (spectralAndBlockMasses e), dimensionScaledFactorialCenteredSitePowerMoment p (N n) e.2)
  have hF n : Measurable (F n) := ((hR n).comp measurable_spectralAndBlockMasses).prodMk
    ((measurable_dimensionScaledSitePowerMomentFluctuation p (N n)).comp measurable_snd)
  have hG n : Measurable (G n) := ((hR n).comp measurable_spectralAndBlockMasses).prodMk
    ((measurable_dimensionScaledFactorialCenteredSitePowerMoment p (N n)).comp measurable_snd)
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hWeak
  intro ε hε
  let D n i := Real.sqrt ((((N n + 1) * L n : ℕ) : ℝ)) *
    (sphericalPowerMomentMean (N n) (p i) - ((p i).factorial : ℝ))
  let B n := ∑ i, ((2 : ℝ) ^ p i * D n i) ^ 2
  have hB : Tendsto B atTop (𝓝 0) := by
    have hT (i : I) : Tendsto (fun n ↦ ((2 : ℝ) ^ p i * D n i) ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ((hShift i).const_mul ((2 : ℝ) ^ p i)).pow 2
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦ hT i
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hFlat
  filter_upwards [hB.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro e he
  by_contra hBad
  have hBdd (i : I) := relativeBlockPowerAverage_bounds_of_flat (hL n)
    (m := markedBlockMass e.2) (fun b ↦ le_of_not_gt fun h ↦ hBad ⟨b, h⟩) (p i)
  have hDiff (i : I) : ((F n e).2 - (G n e).2) i =
      -(relativeBlockPowerAverage (p i) (markedBlockMass e.2) * D n i) := by
    change Real.sqrt ((((N n + 1) * L n : ℕ) : ℝ)) * _ -
      Real.sqrt ((((N n + 1) * L n : ℕ) : ℝ)) * _ = _
    dsimp [D]
    ring
  have hSq : dist (F n e) (G n e) ^ 2 ≤ B n := by
    rw [Prod.dist_eq, show dist (F n e).1 (G n e).1 = 0 from dist_self _, max_eq_right dist_nonneg,
      dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    unfold B
    apply Finset.sum_le_sum
    intro i _
    rw [hDiff, neg_sq]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hBdd i).1 (hBdd i).2 2) (sq_nonneg (D n i))
    simpa only [mul_pow] using h
  have hNear : dist (F n e) (G n e) ≤ ε :=
    (sq_le_sq₀ dist_nonneg hε.le).mp (hSq.trans hn.le)
  exact (not_lt_of_ge hNear) he

end NHBandPoisson
