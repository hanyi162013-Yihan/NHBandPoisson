module

public import NHBandPoisson.BulkGrowingCumulativeSwitchGaussianCoupling
public import NHBandPoisson.EventuallyEqualObservationLaws

/-! The finite-dimensional Gaussian limit is shared by the periodic
and open-cut matrix spectra on the same growing unfolded segments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCumulativeCenteredSwitchCountLaw {W L k : ℕ}
    (s : ℝ) (z : ℂ) (r : ℝ) (t : Fin (k+1) → ℝ) : ProbabilityMeasure (Bool → Fin (k+1) → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCumulativeCenteredSwitchCounts s z r t)

def poissonDiagonalCumulativeSwitchGaussianLimitLaw {k : ℕ} (t : Fin (k+1) → ℝ) :
    ProbabilityMeasure (Bool → Fin (k+1) → ℝ) :=
  (poissonCumulativeSwitchGaussianLimitLaw t).map (fun x _ ↦ x)

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingCumulativeSwitchGaussianLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n))
    {k : ℕ} (t : Fin (k+1) → ℝ) (hT : Monotone t) (hT₀ : t 0 = 0) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointCumulativeCenteredSwitchCountLaw (W:=W n) (L:=L n)
        (s n) (z n) (r n:ℝ) t) atTop (𝓝 (poissonDiagonalCumulativeSwitchGaussianLimitLaw t)) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hMatch⟩ :=
    exists_bandGrowingCumulativeSwitchGaussianCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity t hT hT₀
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  let π (n : ℕ) (p : Ω) := p.2 n
  let d (x : Fin (k+1) → ℝ) (_ : Bool) := x
  let A (n : ℕ) := bandJointCumulativeCenteredSwitchCounts (W:=W n) (L:=L n) (s n) (z n) (r n:ℝ) t
  let F (n : ℕ) (p : State) (j : Fin (k+1)) := poissonCenteredSwitchIncrement 0 (t j) (r n:ℝ) p
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hA n : Measurable (A n) := measurable_bandJointCumulativeCenteredSwitchCounts _ _ _ _
  have hF (n : ℕ) : Measurable (F n) := Measurable.of_eval fun j ↦ measurable_poissonCenteredSwitchIncrement _ _ _
  have hB (n : ℕ) : Measurable (d ∘ F n) := hd.measurable.comp (hF n)
  have hReal : Tendsto (fun n ↦ (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hLaw : Tendsto (fun n ↦ (poissonCenteredSwitchIncrementFamilyLaw (fun _ ↦ 0) t (r n:ℝ)).map d)
      atTop (𝓝 (poissonDiagonalCumulativeSwitchGaussianLimitLaw t)) :=
    (ProbabilityMeasure.continuous_map hd).continuousAt.tendsto.comp
      ((tendsto_poissonCenteredSwitchCumulativeFamilyLaw t hT hT₀).comp hReal)
  have hEq n : (poissonCenteredSwitchIncrementFamilyLaw (fun _ ↦ 0) t (r n:ℝ)).map d =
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
