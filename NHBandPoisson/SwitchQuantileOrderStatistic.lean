module

public import NHBandPoisson.EmpiricalQuantileOrderStatistic
public import NHBandPoisson.BandSwitchEmpiricalCDF
public import NHBandPoisson.PoissonSwitchEmpiricalCDF
public import NHBandPoisson.PoissonNearestTiePrefix

/-! The empirical inverse is the actual ordered switch location,
divided by the length of the observation window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem ncard_inter_Ioo_eq_card_filter {T : Set ℝ} {r t : ℝ}
    (hS : (T ∩ Ioo 0 r).Finite) (ht : t ≤ r) :
    (T ∩ Ioo 0 t).ncard = (hS.toFinset.filter (fun x ↦ x < t)).card := by
  rw [← ncard_coe_finset]
  congr 1
  ext x
  simp only [mem_inter_iff,mem_Ioo,Finset.mem_coe,Finset.mem_filter,Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.1,h.2.2.trans_le ht⟩,h.2.2⟩,fun h ↦ ⟨h.1.1,h.1.2.1,h.2⟩⟩

theorem finite_inter_Ioo_toFinset_subset_Icc {T : Set ℝ} {r : ℝ}
    (hS : (T ∩ Ioo 0 r).Finite) : (hS.toFinset : Set ℝ) ⊆ Icc 0 r :=
  fun _ hx ↦ Ioo_subset_Icc_self (hS.mem_toFinset.mp hx).2

theorem bandSegmentSwitchCountAtNat_eq_card_toFinset {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hS : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandSegmentSwitchCountAtNat s z r A v = (hS.toFinset.card:ℝ) :=
  congrArg (fun k : ℕ ↦ (k:ℝ)) (ncard_eq_toFinset_card _ hS)

theorem bandSwitchEmpiricalCDF_eq_card_filter {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hS : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite)
    (hN : 0 < hS.toFinset.card) (t : unitInterval) :
    (bandSwitchEmpiricalCDF s z r A v t:ℝ) =
      ((hS.toFinset.filter (fun x ↦ x < (t:ℝ)*(r:ℝ))).card:ℝ)/(hS.toFinset.card:ℝ) := by
  let S := hS.toFinset
  let T := nearestTieTimes (bandSegmentUnfoldedPoints s z (cutPairView A v))
  have hN' := bandSegmentSwitchCountAtNat_eq_card_toFinset s z r A v hS
  have hP : 0 < bandSegmentSwitchCountAtNat s z r A v := by
    rw [hN']
    exact_mod_cast hN
  unfold bandSwitchEmpiricalCDF
  rw [dite_eq_left hP]
  change (((T ∩ Ioo 0 ((t:ℝ)*(r:ℝ))).ncard):ℝ)/bandSegmentSwitchCountAtNat s z r A v = _
  have ht : (t:ℝ)*(r:ℝ) ≤ (r:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2
  rw [ncard_inter_Ioo_eq_card_filter hS ht,hN']
  rfl

theorem coe_bandSwitchEmpiricalQuantile_eq_orderStatistic {W L : ℕ}
    (s : ℝ) (z : ℂ) {r : ℕ} (hr : 0 < r) (A : BandMatrix W L) (v : Bool)
    (hS : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite)
    (hN : 0 < hS.toFinset.card) {u : unitInterval} (hu : 0 < (u:ℝ)) :
    (bandSwitchEmpiricalQuantile s z r A v u:ℝ) =
      hS.toFinset.orderEmbOfFin rfl (empiricalQuantileRank hN u)/(r:ℝ) := by
  obtain ⟨h₀,h₁⟩ := empiricalQuantileRank_bounds hN hu
  exact coe_unitIntervalGeneralizedInverse_eq_orderEmbOfFin (by exact_mod_cast hr)
    hS.toFinset (finite_inter_Ioo_toFinset_subset_Icc hS)
    (bandSwitchEmpiricalCDF s z r A v) (monotone_bandSwitchEmpiricalCDF s z r A v)
    (bandSwitchEmpiricalCDF_eq_card_filter s z r A v hS hN) (empiricalQuantileRank hN u) u h₀ h₁

namespace PlanarPoissonSample

theorem ae_poissonSwitchEmpiricalCDF_eq_card_filter (n : ℕ) :
    ∀ᵐ p ∂law, ∃ hS : (segmentNearestTieTimes (n:ℝ) p).Finite,
      poissonLineSwitchCountReal (n:ℝ) p = (hS.toFinset.card:ℝ) ∧
      ∀ (hN : 0 < hS.toFinset.card) (t : unitInterval), (poissonSwitchEmpiricalCDF n p t:ℝ) =
        ((hS.toFinset.filter (fun x ↦ x < (t:ℝ)*(n:ℝ))).card:ℝ)/(hS.toFinset.card:ℝ) := by
  filter_upwards [ae_segmentNearestTieTimes_finite (Nat.cast_nonneg n),
    ae_poissonLineSwitchObservation_measure_eq_count] with p hS hp
  let S := hS.toFinset
  let T := nearestTieTimes (radialSpectralPoint p)
  have hCount (a : ℝ) (ha : a ≤ (n:ℝ)) :
      poissonLineSwitchCountReal a p = ((T ∩ Ioo 0 a).ncard:ℝ) := by
    have hf : (T ∩ Ioo 0 a).Finite := hS.subset (inter_subset_inter_right _ (Ioo_subset_Ioo_right ha))
    rw [poissonLineSwitchCountReal,poissonLineSwitchCount,hp,Measure.restrict_apply measurableSet_Ioo]
    change (Measure.count (Ioo 0 a ∩ T)).toReal = _
    rw [inter_comm,Measure.count_apply hf.measurableSet,← hf.cast_ncard_eq]
    simp
  have hN' : poissonLineSwitchCountReal (n:ℝ) p = (S.card:ℝ) := by
    rw [hCount _ le_rfl]
    exact congrArg (fun k : ℕ ↦ (k:ℝ)) (ncard_eq_toFinset_card _ hS)
  refine ⟨hS,hN',fun hN t ↦ ?_⟩
  have hP : 0 < poissonLineSwitchCountReal (n:ℝ) p := by
    rw [hN']
    exact_mod_cast hN
  unfold poissonSwitchEmpiricalCDF
  rw [dite_eq_left hP]
  change poissonLineSwitchCountReal ((t:ℝ)*(n:ℝ)) p/poissonLineSwitchCountReal (n:ℝ) p = _
  have ht : (t:ℝ)*(n:ℝ) ≤ (n:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2
  rw [hCount _ ht,ncard_inter_Ioo_eq_card_filter hS ht,hN']
  rfl

theorem ae_coe_poissonSwitchEmpiricalQuantile_eq_orderStatistic (n : ℕ) (hn : 0 < n) :
    ∀ᵐ p ∂law, ∃ hS : (segmentNearestTieTimes (n:ℝ) p).Finite,
      ∀ (hN : 0 < hS.toFinset.card) (u : unitInterval), 0 < (u:ℝ) →
        (poissonSwitchEmpiricalQuantile n p u:ℝ) =
          hS.toFinset.orderEmbOfFin rfl (empiricalQuantileRank hN u)/(n:ℝ) := by
  filter_upwards [ae_poissonSwitchEmpiricalCDF_eq_card_filter n] with p ⟨hS,_,hF⟩
  refine ⟨hS,fun hN u hu ↦ ?_⟩
  obtain ⟨h₀,h₁⟩ := empiricalQuantileRank_bounds hN hu
  exact coe_unitIntervalGeneralizedInverse_eq_orderEmbOfFin (by exact_mod_cast hn)
    hS.toFinset (finite_inter_Ioo_toFinset_subset_Icc hS)
    (poissonSwitchEmpiricalCDF n p) (monotone_poissonSwitchEmpiricalCDF n p)
    (hF hN) (empiricalQuantileRank hN u) u h₀ h₁

end PlanarPoissonSample

end NHBandPoisson
