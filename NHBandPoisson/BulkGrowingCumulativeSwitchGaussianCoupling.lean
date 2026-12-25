module

public import NHBandPoisson.BulkGrowingSwitchCountFamily
public import NHBandPoisson.PoissonCumulativeSwitchGaussianLimit

/-! One growing unfolding scale matches the periodic and open-cut
switch counts at all prescribed cumulative observation times. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCumulativeCenteredSwitchCounts {W L k : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (t : Fin (k+1) → ℝ) (A : BandMatrix W L) (v : Bool) (j : Fin (k+1)) : ℝ :=
  (((bandSegmentTieTimes s z (t j*r) (cutPairView A v)).ncard:ℝ)-(4/Real.pi)*(t j*r))/Real.sqrt r

theorem measurable_bandJointCumulativeCenteredSwitchCounts {W L k : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (t : Fin (k+1) → ℝ) :
    Measurable (bandJointCumulativeCenteredSwitchCounts (W:=W) (L:=L) s z r t) := by
  refine Measurable.of_eval fun v ↦ Measurable.of_eval fun j ↦ ?_
  have hX (i : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ bandSegmentUnfoldedPoints s z (cutPairView A v) i) :=
    (measurable_pi_apply i).comp ((measurable_unfoldedRingEigenvalues s z).comp (measurable_cutPairView W L v))
  exact (((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_ncard_nearestTieTimes_inter_Ioo hX (t j*r))).sub_const _).div_const _

set_option maxHeartbeats 10000000 in
theorem exists_bandGrowingCumulativeSwitchGaussianCoupling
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
      ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = law.prod openUnitUniform ∧
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        ∀ᵐ p ∂P, ∀ᶠ n in atTop,
          bandJointCumulativeCenteredSwitchCounts (s n) (z n) (r n:ℝ) t (p.2 n) =
            fun _ j ↦ poissonCenteredSwitchIncrement 0 (t j) (r n:ℝ) p.1.1 := by
  classical
  intro s
  let u (j : ℕ) :=
    if hj : j < k+1 then if 0 < t ⟨j,hj⟩ then t ⟨j,hj⟩ else 1 else 1
  have hu j : 0 < u j := by
    unfold u
    split
    · split
      · assumption
      · exact zero_lt_one
    · exact zero_lt_one
  have hTNonneg (j : Fin (k+1)) : 0 ≤ t j := hT₀ ▸ hT (Fin.zero_le _)
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  have hS : Tendsto s atTop atTop := tendsto_bulkMeanUnfoldingScale_atTop W L z hN hDensity
  obtain ⟨r,hR₀,hR,hShrink,hCount⟩ := exists_bandGrowingSwitchCountFamily_on_orderedCoupling
    W L s z hN hS (fun _ ↦ Real.sqrt_nonneg _) P hTarget hAS u hu
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hC (n : ℕ) (j : Fin (k+1)) : ∀ᵐ p ∂P,
      poissonSwitchCountRealBetween 0 (t j*(r n:ℝ)) (τ p) =
        ((segmentNearestTieTimes (t j*(r n:ℝ)) (τ p)).ncard:ℝ) := by
    filter_upwards [hτ.quasiMeasurePreserving.ae
      (ae_poissonLineSwitchObservation_measure_eq_count_ncard measurableSet_Ioo
        (Metric.isBounded_Ioo 0 (t j*(r n:ℝ))))] with p hp
    change ((poissonLineSwitchObservation (τ p)).measure (Ioo 0 (t j*(r n:ℝ)))).toReal =
      ((nearestTieTimes (radialSpectralPoint (τ p)) ∩ Ioo 0 (t j*(r n:ℝ))).ncard:ℝ)
    rw [hp,ENNReal.toReal_natCast]
  refine ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,?_⟩
  filter_upwards [hCount,ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hC n)] with p hp hP
  have hEvent : ∀ᶠ n in atTop, ∀ j : Fin (k+1), ∀ v : Bool,
      bandJointCumulativeCenteredSwitchCounts (s n) (z n) (r n:ℝ) t (p.2 n) v j =
        poissonCenteredSwitchIncrement 0 (t j) (r n:ℝ) (τ p) := by
    apply eventually_all.mpr
    intro j
    by_cases h : 0 < t j
    · have hU : u j.val = t j := by
        unfold u
        rw [dite_eq_left j.isLt,ite_eq_left h]
      filter_upwards [hp j.val] with n hn
      intro v
      rw [hU] at hn
      rw [bandJointCumulativeCenteredSwitchCounts,poissonCenteredSwitchIncrement_eq (hTNonneg j)
        (Nat.cast_nonneg _),zero_mul,sub_zero,hP n j,(hn v).2]
    · have h0 : t j = 0 := le_antisymm (le_of_not_gt h) (hTNonneg j)
      apply Eventually.of_forall
      intro n v
      rw [bandJointCumulativeCenteredSwitchCounts,h0,poissonCenteredSwitchIncrement_eq le_rfl (Nat.cast_nonneg _)]
      simp [bandSegmentTieTimes,poissonSwitchCountRealBetween,poissonLineSwitchCount]
  exact hEvent.mono fun n hn ↦ funext fun v ↦ funext fun j ↦ hn j v

end NHBandPoisson
