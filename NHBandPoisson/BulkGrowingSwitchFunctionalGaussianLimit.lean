module

public import NHBandPoisson.BulkGrowingSwitchPathCoupling
public import NHBandPoisson.EventuallyEqualObservationLaws
public import NHBandPoisson.PoissonSwitchFunctionalGaussianLimit

/-! Both interpolated matrix views converge jointly to the same
Brownian path on a growing unfolded and shrinking physical segment. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointInterpolatedCenteredSwitchPathLaw {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) : ProbabilityMeasure (Bool → C(unitInterval, ℝ)) :=
  observationLaw (matrixLaw W L) (measurable_bandJointInterpolatedCenteredSwitchPath s z r)

def poissonDiagonalSwitchBrownianPathLaw : ProbabilityMeasure (Bool → C(unitInterval, ℝ)) :=
  poissonSwitchBrownianPathLaw.map (fun f _ ↦ f)

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingSwitchFunctionalGaussianLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointInterpolatedCenteredSwitchPathLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchBrownianPathLaw) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hMatch⟩ :=
    exists_bandGrowingSwitchPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  let π (n : ℕ) (p : Ω) := p.2 n
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let A (n : ℕ) := bandJointInterpolatedCenteredSwitchPath (W:=W n) (L:=L n) (s n) (z n) (r n)
  let F (n : ℕ) := poissonInterpolatedCenteredSwitchPath (r n)
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hA n : Measurable (A n) := measurable_bandJointInterpolatedCenteredSwitchPath _ _ _
  have hF n : Measurable (F n) := measurable_poissonInterpolatedCenteredSwitchPath (r n)
  have hB n : Measurable (d ∘ F n) := hd.measurable.comp (hF n)
  have hLaw : Tendsto (fun n ↦ (poissonInterpolatedCenteredSwitchPathLaw (r n)).map d)
      atTop (𝓝 poissonDiagonalSwitchBrownianPathLaw) :=
    (ProbabilityMeasure.continuous_map hd).continuousAt.tendsto.comp
      (tendsto_poissonInterpolatedCenteredSwitchPathLaw.comp hR)
  have hEq n : (poissonInterpolatedCenteredSwitchPathLaw (r n)).map d =
      observationLaw P ((hB n).comp hτ.measurable) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (law.map (F n)).map d = P.map ((d ∘ F n) ∘ τ)
    rw [← Measure.map_map (hB n) hτ.measurable,hτ.map_eq,Measure.map_map hd.measurable (hF n)]
  simp_rw [hEq] at hLaw
  have h := tendsto_observationLaw_of_ae_eventually_eq P
    (fun n ↦ (hB n).comp hτ.measurable) (fun n ↦ (hA n).comp (hπ n))
    (hMatch.mono fun _ hp ↦ hp.mono fun _ hn ↦ hn.symm) hLaw
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (A n ∘ π n) = (matrixLaw (W n) (L n)).map (A n)
  rw [← Measure.map_map (hA n) (hπ n),hSource]

end NHBandPoisson
