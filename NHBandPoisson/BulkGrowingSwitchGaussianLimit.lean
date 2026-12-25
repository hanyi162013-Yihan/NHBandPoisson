module

public import NHBandPoisson.BulkGrowingGeometricSwitchRate
public import NHBandPoisson.PoissonSwitchGaussianLimit
public import NHBandPoisson.EventuallyEqualObservationLaws

/-! Both matrix views have a common Gaussian fluctuation limit on
one growing unfolded observation segment. Their centered counts
eventually coincide with the same Poisson count on the coupling. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCenteredSwitchCount {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  (((bandSegmentTieTimes s z r (cutPairView A v)).ncard:ℝ)-(4/Real.pi)*r)/Real.sqrt r

theorem measurable_bandJointCenteredSwitchCount {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointCenteredSwitchCount (W:=W) (L:=L) s z r) := by
  apply measurable_pi_iff.mpr
  intro v
  have hX (i : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ bandSegmentUnfoldedPoints s z (cutPairView A v) i) :=
    (measurable_pi_apply i).comp ((measurable_unfoldedRingEigenvalues s z).comp (measurable_cutPairView W L v))
  exact (((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_ncard_nearestTieTimes_inter_Ioo hX r)).sub_const _).div_const _

def bandJointCenteredSwitchCountLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) : ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCenteredSwitchCount s z r)

def poissonDiagonalSwitchGaussianLimitLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonSwitchGaussianLimitLaw.map (fun x _ ↦ x)

private theorem ae_poissonLineSwitchCountReal_eq_ncard_segmentNearestTieTimes (r : ℝ) :
    ∀ᵐ p ∂law, poissonLineSwitchCountReal r p = ((segmentNearestTieTimes r p).ncard:ℝ) := by
  filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count_ncard measurableSet_Ioo
    (Metric.isBounded_Ioo 0 r)] with p hp
  change ((poissonLineSwitchObservation p).measure (Ioo 0 r)).toReal =
    ((nearestTieTimes (radialSpectralPoint p) ∩ Ioo 0 r).ncard:ℝ)
  rw [hp,ENNReal.toReal_natCast]

set_option maxHeartbeats 8000000 in
theorem exists_bandGrowingSwitchGaussianCoupling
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
      ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = law.prod openUnitUniform ∧
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        ∀ᵐ p ∂P, ∀ᶠ n in atTop,
          bandJointCenteredSwitchCount (s n) (z n) (r n:ℝ) (p.2 n) =
            fun _ ↦ poissonCenteredSwitchCount (r n:ℝ) p.1.1 := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hMatch⟩ :=
    exists_bandGrowingGeometricSwitchRateCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,?_⟩
  have hCount : ∀ᵐ p ∂P, ∀ n, poissonLineSwitchCountReal (r n:ℝ) (τ p) =
      ((segmentNearestTieTimes (r n:ℝ) (τ p)).ncard:ℝ) :=
    ae_all_iff.mpr (fun n ↦ hτ.quasiMeasurePreserving.ae
      (ae_poissonLineSwitchCountReal_eq_ncard_segmentNearestTieTimes (r n:ℝ)))
  filter_upwards [hMatch,hCount] with p hp hC
  filter_upwards [hp.1] with n hn
  funext v
  rw [bandJointCenteredSwitchCount,poissonCenteredSwitchCount_eq (Nat.cast_nonneg _),hC n,(hn v).2]

set_option maxHeartbeats 8000000 in
theorem exists_tendsto_bandGrowingSwitchGaussianLaw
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
      Tendsto (fun n ↦ bandJointCenteredSwitchCountLaw (W:=W n) (L:=L n) (s n) (z n) (r n:ℝ))
        atTop (𝓝 poissonDiagonalSwitchGaussianLimitLaw) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hMatch⟩ :=
    exists_bandGrowingSwitchGaussianCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  let π (n : ℕ) (p : Ω) := p.2 n
  let d (x : ℝ) (_ : Bool) := x
  let A (n : ℕ) := bandJointCenteredSwitchCount (W:=W n) (L:=L n) (s n) (z n) (r n:ℝ)
  let B (n : ℕ) := d ∘ poissonCenteredSwitchCount (r n:ℝ)
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hA n : Measurable (A n) := measurable_bandJointCenteredSwitchCount _ _ _
  have hB n : Measurable (B n) := hd.measurable.comp (measurable_poissonCenteredSwitchCount _)
  have hReal : Tendsto (fun n ↦ (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hLaw : Tendsto (fun n ↦ (poissonCenteredSwitchCountLaw (r n:ℝ)).map d)
      atTop (𝓝 poissonDiagonalSwitchGaussianLimitLaw) :=
    (ProbabilityMeasure.continuous_map hd).continuousAt.tendsto.comp
      (tendsto_poissonCenteredSwitchCountLaw.comp hReal)
  have hEq n : (poissonCenteredSwitchCountLaw (r n:ℝ)).map d =
      observationLaw P ((hB n).comp hτ.measurable) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (law.map (poissonCenteredSwitchCount (r n:ℝ))).map d = P.map (B n ∘ τ)
    rw [← Measure.map_map (hB n) hτ.measurable,hτ.map_eq,
      Measure.map_map hd.measurable (measurable_poissonCenteredSwitchCount _)]
  simp_rw [hEq] at hLaw
  have h := tendsto_observationLaw_of_ae_eventually_eq P
    (fun n ↦ (hB n).comp hτ.measurable) (fun n ↦ (hA n).comp (hπ n))
    (hMatch.mono fun _ hp ↦ hp.mono fun _ hn ↦ hn.symm) hLaw
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (A n ∘ π n) = (matrixLaw (W n) (L n)).map (A n)
  rw [← Measure.map_map (hA n) (hπ n),hSource]

end NHBandPoisson
