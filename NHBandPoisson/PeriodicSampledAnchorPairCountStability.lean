module

public import NHBandPoisson.MarkedPoissonSinglePairCount
public import NHBandPoisson.PeriodicSampledAnchorPairMean

/-! Marked window counts are stable under changes to a region
when its symmetric difference contains no point. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem singleton_prod_symmDiff {X Y : Type*} (b : X) (D C : Set Y) :
    ({b} ×ˢ D) ∆ ({b} ×ˢ C) = {b} ×ˢ (D ∆ C) := by
  ext p
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_prod]
  tauto

theorem markedVagueCount_orientedPairWindow_eq_of_null_diff
    (q : MarkedVagueSpectrum) (b : Bool) (D C : Set (ℂ × ℝ))
    (hZero : q.measure ({b} ×ˢ (D ∆ C)) = 0) :
    markedVagueCount ({b} ×ˢ D) q = markedVagueCount ({b} ×ˢ C) q := by
  have h : q.measure (({b} ×ˢ D) ∆ ({b} ×ˢ C)) = 0 := by rwa [singleton_prod_symmDiff]
  have he := measure_congr (measure_symmDiff_eq_zero_iff.mp h)
  unfold markedVagueCount
  simp_rw [measureReal_def, he]

variable {W L : ℕ} [NeZero L]

theorem measurable_periodicSampledAnchorPairCount (b : Bool) (s : ℝ) (z : ℂ)
    {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) :
    Measurable (periodicSampledAnchorPairCount (W := W) (L := L) b s z D) :=
  (measurable_markedVagueCount ((measurableSet_singleton _).prod hD)).comp
    (continuous_sampledAnchorSpectralProjection.measurable.comp (measurable_periodicSampledAnchorProfileObservation s z))

theorem periodicSampledAnchorPairCount_cast_eq_measure (b : Bool) (s : ℝ) (z : ℂ)
    {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) (p : FullAnchorInput W L) :
    (periodicSampledAnchorPairCount b s z D p : ℝ≥0∞) =
      (sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation s z p)).measure ({b} ×ˢ D) := by
  have hE : MeasurableSet ({b} ×ˢ D) := (measurableSet_singleton _).prod hD
  unfold periodicSampledAnchorPairCount
  rw [sampledAnchorSpectralProjection_eq_wholeOriented, markedVagueCount_wholeOrientedObservation _ hE]
  exact (FiniteBorelObservation.ofAtoms_measure_eq_atomCount _ _ hE).symm

theorem periodicSampledAnchorPairCount_eq_of_no_diff (b : Bool) (s : ℝ) (z : ℂ)
    {D C : Set (ℂ × ℝ)} (hD : MeasurableSet D) (hC : MeasurableSet C) (p : FullAnchorInput W L)
    (hZero : periodicSampledAnchorPairCount b s z (D ∆ C) p = 0) :
    periodicSampledAnchorPairCount b s z D p = periodicSampledAnchorPairCount b s z C p := by
  apply markedVagueCount_orientedPairWindow_eq_of_null_diff
  rw [← periodicSampledAnchorPairCount_cast_eq_measure b s z (hD.symmDiff hC) p, hZero, Nat.cast_zero]

theorem integrable_periodicSampledAnchorPairCount (b : Bool) (s : ℝ) (z : ℂ)
    {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) :
    Integrable (fun p ↦ (periodicSampledAnchorPairCount b s z D p : ℝ)) (fullOrientedLineAnchorLaw W L) := by
  have hMeas : Measurable (fun p : FullAnchorInput W L ↦ (periodicSampledAnchorPairCount b s z D p : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_periodicSampledAnchorPairCount b s z hD)
  apply Integrable.of_bound hMeas.aestronglyMeasurable (Fintype.card (Site W L) : ℝ)
  apply ae_of_all
  intro p
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), periodicSampledAnchorPairCount_cast_eq_sum b s z hD]
  calc
    _ ≤ ∑ _j : Fin (Fintype.card (Site W L)), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
      indicator_le_self' (fun _ _ ↦ zero_le_one) _
    _ = _ := by simp

namespace MarkedPoissonSample

theorem orientedPairCount_eq_of_no_diff (x : State) (b : Bool)
    {D C : Set (ℂ × ℝ)} (hD : MeasurableSet D) (hC : MeasurableSet C)
    {B : Set ℂ} (hBb : Bornology.IsBounded B) (hSub : D ∆ C ⊆ B ×ˢ univ)
    (hZero : orientedPairCount b (D ∆ C) x = 0) :
    orientedPairCount b D x = orientedPairCount b C x := by
  apply markedVagueCount_orientedPairWindow_eq_of_null_diff
  change atoms x ({b} ×ˢ (D ∆ C)) = 0
  rw [← orientedPairCount_natCast_eq_atoms x b (hD.symmDiff hC) hBb hSub, hZero, Nat.cast_zero]

end MarkedPoissonSample

end NHBandPoisson
