module

public import NHBandPoisson.CrossoverRankOneDriverJointCubic
public import NHBandPoisson.CrossoverFreeDriverBrownianSplit
public import NHBandPoisson.CrossoverDriverMarkedRankInput
public import NHBandPoisson.MarkedVaryingReadout

/-! The first step of the marked recursion closes one log diagonal and
has constant return density. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverBrownianFramePaths (k : ℕ) (T : ℝ) : ProbabilityMeasure (K[k] → B) :=
  ProbabilityMeasure.pi (fun _ : K[k] ↦ crossoverBrownianFreeDriverLaw T)

theorem exists_tendsto_crossoverMarkedClosedStateAndReturn_rankOne
    {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] [SecondCountableTopology M]
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (q W : ℕ → ℝ) (T : ℝ)
    (ρ : ∀ n, ProbabilityMeasure (M × CrossoverHierarchicalFrameDrivers (l n) 1))
    (G : ProbabilityMeasure M)
    (hMarked : Tendsto (fun n ↦ (ρ n).map (Prod.map id
      (crossoverFreeDriverPath (l n) 1 (ginibreCyclicComplexRowCovariance (l n) (q n) (W n)))))
      atTop (𝓝 (G.prod (crossoverBrownianFramePaths 1 T)))) :
    ∃ Q : ProbabilityMeasure (X[1] × ℝ), (∀ᵐ p : X[1] × ℝ ∂(Q : Measure (X[1] × ℝ)), 0 < p.2) ∧
      Tendsto (fun n ↦ (ρ n).map (Prod.map id (crossoverDriverClosedStateWithReturn (l n) 1 (q n) (W n))))
        atTop (𝓝 (G.prod Q)) := by
  let J n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
  let A (f : K[1] → B) := (1/2:ℝ) • unitIntervalBridge (f (.inl 0))
  let Fn (n : ℕ) (f : K[1] → B) := ((crossoverRankOneLogVector (A f),
    crossoverPathResample (l n) (crossoverRankOnePositivePath (A f))), (1:ℝ))
  let F₀ (f : K[1] → B) := ((crossoverRankOneLogVector (A f), crossoverRankOnePositivePath (A f)), (1:ℝ))
  have hE : Continuous (fun f : K[1] → B ↦ f (.inl 0)) := continuous_apply (Sum.inl 0 : K[1])
  have hA : Continuous A := (continuous_unitIntervalBridge.comp hE).const_smul (1/2:ℝ)
  have hLog := continuous_crossoverRankOneLogVector.comp hA
  have hPath := continuous_crossoverRankOnePositivePath.comp hA
  have hFn (n : ℕ) : Measurable (Fn n) := ((hLog.prodMk
    ((continuous_crossoverPathResample _).comp hPath)).prodMk continuous_const).measurable
  have hF₀ : Continuous F₀ := (hLog.prodMk hPath).prodMk continuous_const
  have h := tendsto_probabilityMeasure_map_prod_of_varying_readout hMarked Fn hFn F₀ hF₀
    (fun ψ hψ x x₀ hx ↦ ((hLog.continuousAt.tendsto.comp hx).prodMk_nhds
      (tendsto_crossoverPathResample_of_tendsto (l ∘ ψ) (hL.comp hψ)
        (hPath.continuousAt.tendsto.comp hx))).prodMk_nhds tendsto_const_nhds)
  let Q := (crossoverBrownianFramePaths 1 T).map F₀
  refine ⟨Q,?_,h.congr (fun n ↦ ?_)⟩
  · change ∀ᵐ x : X[1] × ℝ ∂(crossoverBrownianFramePaths 1 T : Measure (K[1] → B)).map F₀, 0 < x.2
    rw [ae_map_iff hF₀.measurable.aemeasurable (measurableSet_lt measurable_const measurable_snd)]
    exact ae_of_all _ fun _ ↦ zero_lt_one
  · have h₁ : Measurable (Prod.map (id : M → M) (crossoverFreeDriverPath (l n) 1 (J n))) :=
      measurable_id.prodMap (measurable_crossoverFreeDriverPath _ _ _)
    rw [probabilityMeasure_map_comp _ h₁ (measurable_id.prodMap (hFn n))]
    congr 1
    funext p
    refine Prod.ext ?_ ?_
    · rfl
    · exact Prod.ext (crossoverClosedDriverStatePath_rankOne (J n) p.2).symm
        (crossoverDriverReturnWeight_rankOne (l n) (q n) (W n) p.2).symm

end NHBandPoisson
