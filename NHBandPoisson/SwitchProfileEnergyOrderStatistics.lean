module

public import NHBandPoisson.EmpiricalProfileEnergyOrderStatistics
public import NHBandPoisson.SwitchQuantileOrderStatistic
public import NHBandPoisson.SwitchProfileEnergyLimit

/-! The finite-sample integrated squared switch error is the
Cramér–von Mises sum over the actual switch locations. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

theorem bandJointCountNormalizedSwitchProfileEnergy_eq_orderStatistics_sum {W L : ℕ}
    (s : ℝ) (z : ℂ) {r : ℕ} (hr : 0 < r) (A : BandMatrix W L) (v : Bool)
    (hS : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) (hN : 0 < hS.toFinset.card) :
    bandJointCountNormalizedSwitchProfileEnergy s z r A v =
      (∑ i : Fin hS.toFinset.card,
        (hS.toFinset.orderEmbOfFin rfl i/(r:ℝ)-((i.val:ℝ)+1/2)/(hS.toFinset.card:ℝ))^2)+
        1/(12*(hS.toFinset.card:ℝ)) := by
  unfold bandJointCountNormalizedSwitchProfileEnergy
  rw [bandSegmentSwitchCountAtNat_eq_card_toFinset s z r A v hS]
  exact unitIntervalProfileEnergy_eq_orderStatistics_sum (by exact_mod_cast hr) hS.toFinset
    (finite_inter_Ioo_toFinset_subset_Icc hS) hN (bandSwitchEmpiricalCDF s z r A v)
    (monotone_bandSwitchEmpiricalCDF s z r A v) (bandSwitchEmpiricalCDF_eq_card_filter s z r A v hS hN)

namespace PlanarPoissonSample

theorem ae_poissonCountNormalizedSwitchProfileEnergy_eq_orderStatistics_sum (n : ℕ) (hn : 0 < n) :
    ∀ᵐ p ∂law, ∃ hS : (segmentNearestTieTimes (n:ℝ) p).Finite,
      0 < hS.toFinset.card →
      poissonCountNormalizedSwitchProfileEnergy n p =
        (∑ i : Fin hS.toFinset.card,
          (hS.toFinset.orderEmbOfFin rfl i/(n:ℝ)-((i.val:ℝ)+1/2)/(hS.toFinset.card:ℝ))^2)+
          1/(12*(hS.toFinset.card:ℝ)) := by
  filter_upwards [ae_poissonSwitchEmpiricalCDF_eq_card_filter n] with p ⟨hS,hCount,hCDF⟩
  refine ⟨hS,fun hN ↦ ?_⟩
  unfold poissonCountNormalizedSwitchProfileEnergy
  rw [hCount]
  exact unitIntervalProfileEnergy_eq_orderStatistics_sum (by exact_mod_cast hn) hS.toFinset
    (finite_inter_Ioo_toFinset_subset_Icc hS) hN (poissonSwitchEmpiricalCDF n p)
    (monotone_poissonSwitchEmpiricalCDF n p) (hCDF hN)

end PlanarPoissonSample

end NHBandPoisson
