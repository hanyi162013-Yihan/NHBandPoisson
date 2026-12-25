module

public import NHBandPoisson.DimensionScaledSitePowerMoments
public import NHBandPoisson.FlatProfileUniformTolerance
public import NHBandPoisson.ObservationPairWithConstantLimit

/-! On asymptotically flat profiles the exact mean centered power
statistic also has the same limit at the square-root dimension scale. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def sitePowerMomentProfileScale (p : I → ℕ) {L : ℕ} (m : Fin L → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt (relativeBlockPowerAverage (2 * p i) m))

theorem measurable_sitePowerMomentProfileScale (p : I → ℕ) (L : ℕ) :
    Measurable (sitePowerMomentProfileScale (L := L) p) :=
  (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ Real.continuous_sqrt.measurable.comp
      (measurable_relativeBlockPowerAverage (2 * p i)))

def onePowerMomentProfileScale (I : Type*) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun _ : I ↦ (1 : ℝ))

omit [Fintype I] in
theorem tendsto_sitePowerMomentProfileScale_of_flat (p : I → ℕ)
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (m : ∀ n, Fin (L n) → ℝ)
    (hFlat : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε) :
    Tendsto (fun n ↦ sitePowerMomentProfileScale p (m n)) atTop (𝓝 (onePowerMomentProfileScale I)) := by
  have hT : Tendsto (fun n i ↦ Real.sqrt (relativeBlockPowerAverage (2 * p i) (m n))) atTop
      (𝓝 (fun _ : I ↦ (1 : ℝ))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_relativeBlockPowerAverage_of_flat L hL m hFlat (2 * p i)))
  exact (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.tendsto.comp hT

def applySitePowerProfileScale {X : Type*}
    (v : (X × EuclideanSpace ℝ I) × EuclideanSpace ℝ I) : X × EuclideanSpace ℝ I :=
  (v.1.1, WithLp.toLp 2 (fun i ↦ v.2 i * v.1.2 i))

omit [Fintype I] in
theorem continuous_applySitePowerProfileScale {X : Type*} [TopologicalSpace X] :
    Continuous (applySitePowerProfileScale (X := X) (I := I)) :=
  (continuous_fst.comp continuous_fst).prodMk
    ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp (continuous_pi fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).comp (continuous_snd.comp continuous_fst))))

omit [Fintype I] in
theorem applySitePowerProfileScale_one {X : Type*} (q : X × EuclideanSpace ℝ I) :
    applySitePowerProfileScale (q, onePowerMomentProfileScale I) = q := by
  apply Prod.ext
  · rfl
  · ext i
    change (1 : ℝ) * q.2 i = q.2 i
    exact one_mul _

set_option maxHeartbeats 1900000 in
theorem tendsto_dimensionScaledSitePowerMomentJointLaw_of_flat {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    (hMass : ∀ n, ∀ᵐ e ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ b, 0 < markedBlockMass e.2 b)
    (hFlat : ∀ ε > 0, Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
      {e | ∃ b, ε < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0))
    {H : ProbabilityMeasure (X × EuclideanSpace ℝ I)}
    (hWeak : Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_markedSitePowerMomentVector p (N n)).comp measurable_snd))) atTop (𝓝 H)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledSitePowerMomentFluctuation p (N n)).comp measurable_snd))) atTop (𝓝 H) := by
  let V := EuclideanSpace ℝ I
  let μ n := (M n : Measure (EigenpairMark (N n + 1) (L n)))
  let A n (e : EigenpairMark (N n + 1) (L n)) := (R n (spectralAndBlockMasses e), markedSitePowerMomentVector p (N n) e.2)
  let S n (e : EigenpairMark (N n + 1) (L n)) := sitePowerMomentProfileScale p (markedBlockMass e.2)
  let c := onePowerMomentProfileScale I
  have hA n : Measurable (A n) := ((hR n).comp measurable_spectralAndBlockMasses).prodMk
    ((measurable_markedSitePowerMomentVector p (N n)).comp measurable_snd)
  have hS n : Measurable (S n) := (measurable_sitePowerMomentProfileScale p (L n)).comp
    (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp measurable_snd)
  have hScale : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {e | ε < dist (S n e) c}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ, hNear⟩ := exists_flatProfileTolerance_of_sequenceLimit
      (fun L m ↦ sitePowerMomentProfileScale (L := L) p m) c
      (tendsto_sitePowerMomentProfileScale_of_flat p) (Metric.ball_mem_nhds c hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hFlat δ hδ)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro e he
    by_contra hBad
    have hNear' : S n e ∈ Metric.ball c ε := hNear (L n) (hL n) (markedBlockMass e.2)
      fun b ↦ le_of_not_gt fun h ↦ hBad ⟨b, h⟩
    exact (not_lt_of_ge (Metric.mem_ball.mp hNear').le) he
  have hPair := tendsto_pairObservationLaw_of_constant_second μ hA hS H c hWeak hScale
  let F := applySitePowerProfileScale (X := X) (I := I)
  have hF : Continuous F := continuous_applySitePowerProfileScale
  have hT := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hPair
  have hLim : (H.map (fun x ↦ (x, c))).map F = H := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((H : Measure (X × V)).map (fun x ↦ (x, c))).map F = _
    have hC : Measurable (fun x : X × V ↦ (x, c)) := measurable_id.prodMk measurable_const
    rw [Measure.map_map hF.measurable hC]
    rw [show F ∘ (fun x ↦ (x, c)) = id from funext applySitePowerProfileScale_one, Measure.map_id]
  rw [hLim] at hT
  refine hT.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ n).map (fun e ↦ (A n e, S n e))).map F =
    (μ n).map (fun e ↦ (R n (spectralAndBlockMasses e), dimensionScaledSitePowerMomentFluctuation p (N n) e.2))
  rw [Measure.map_map hF.measurable ((hA n).prodMk (hS n))]
  apply Measure.map_congr
  filter_upwards [hMass n] with e he
  apply Prod.ext
  · rfl
  · ext i
    exact (dimensionScaledSitePowerMomentFluctuation_apply p (N n) e.2 (hL n) he i).symm

end NHBandPoisson
