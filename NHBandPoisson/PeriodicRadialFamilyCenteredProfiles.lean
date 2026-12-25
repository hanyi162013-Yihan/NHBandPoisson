module

public import NHBandPoisson.PeriodicFamilyAnchorMarginal
public import NHBandPoisson.PeriodicCenteredRankJointLaw
public import NHBandPoisson.PeriodicSampledFamilyAnchorLimit

/-! For a finite radial family, centering each eigenline at its
own sampled anchor makes all its circular profiles collapse jointly. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function Metric
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev CenteredRadialFamilyObservation (k : ℕ) :=
  RadialFamilyMarks k × (Fin k → CircleBlockProfileMark)

instance (k : ℕ) : BorelSpace (CenteredRadialFamilyObservation k) := by
  have : SecondCountableTopology CircleBlockProfileMark := inferInstance
  have : BorelSpace (Fin k → CircleBlockProfileMark) := inferInstance
  infer_instance

variable {W L k : ℕ} [NeZero L]

def periodicRadialFamilyCenteredProfiles (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) (p : BandMatrix W L × (Fin k → Fin L)) :
    Fin k → CircleBlockProfileMark :=
  fun i ↦ periodicSelectedCircleProfileMark (left i) (periodicRadialRankLineIndex (left i) s z (r i))
    (rotateRingBlocks (p.2 i) p.1)

theorem measurable_rotateRingBlocks_family_coordinate (i : Fin k) :
    Measurable (fun p : BandMatrix W L × (Fin k → Fin L) ↦ rotateRingBlocks (p.2 i) p.1) :=
  (measurable_fst.comp measurable_centerAtRingAnchor).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_periodicRadialFamilyCenteredProfiles (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) : Measurable (periodicRadialFamilyCenteredProfiles left s z r) :=
  Measurable.of_eval fun i ↦ (measurable_periodicSelectedCircleProfileMark (left i)
    (measurable_periodicRadialRankLineIndex (left i) s z (r i))).comp
    (measurable_rotateRingBlocks_family_coordinate i)

def periodicCenteredRadialFamilyObservationLaw (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) : ProbabilityMeasure (CenteredRadialFamilyObservation k) :=
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  let : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
    isProbabilityMeasure_familyLineAnchorLaw left (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))
  observationLaw (familyLineAnchorLaw left select)
    ((measurable_periodicSampledRadialFamilyMarks left s z r).prodMk
      (measurable_periodicRadialFamilyCenteredProfiles left s z r))

omit [NeZero L] in
def BulkPeriodicCenteredRadialFamilyObservationLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ),
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ periodicCenteredRadialFamilyObservationLaw left (s n) (z n) (r n)) atTop
            (𝓝 ((poissonRadialFamilyMarkLaw q).map (fun p ↦ (p, fun _ : Fin k ↦ circleZeroProfileMark))))

omit [NeZero L] in
theorem bulkPeriodicCenteredRadialFamilyObservationLaw_of_sampled_and_centeredLimits
    (hSampled : BulkPeriodicSampledRadialFamilyMarkLaw) (hCircle : BulkPeriodicRadialRankCenteredCircleProfileLimit) :
    BulkPeriodicCenteredRadialFamilyObservationLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz k q r hr left
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let select n i := periodicRadialRankLineIndex (left i) (s n) (z n) (r n i)
  have hSelect n i : Measurable (select n i) := measurable_periodicRadialRankLineIndex (left i) _ _ _
  let μ n := familyLineAnchorLaw left (select n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasure_familyLineAnchorLaw left (hSelect n)
  let F n := periodicSampledRadialFamilyMarks left (s n) (z n) (r n)
  let G n := periodicRadialFamilyCenteredProfiles left (s n) (z n) (r n)
  have hF n : Measurable (F n) := measurable_periodicSampledRadialFamilyMarks left _ _ _
  have hG n : Measurable (G n) := measurable_periodicRadialFamilyCenteredProfiles left _ _ _
  have hNear : ∀ d > 0, Tendsto (fun n ↦ (μ n).real {p | d < dist (G n p) (fun _ ↦ circleZeroProfileMark)}) atTop
      (𝓝 0) := by
    intro d hd
    let U n i := {p | d < dist (G n p i) circleZeroProfileMark}
    have hOne (i : Fin k) : Tendsto (fun n ↦ (μ n).real (U n i)) atTop (𝓝 0) := by
      let E n := {A | d < dist (periodicSelectedCircleProfileMark (left i) (select n i) A) circleZeroProfileMark}
      let T n (p : BandMatrix (W n) (L n) × (Fin k → Fin (L n))) := rotateRingBlocks (p.2 i) p.1
      have hE n : MeasurableSet (E n) := measurableSet_lt measurable_const
        ((measurable_periodicSelectedCircleProfileMark (left i) (hSelect n i)).dist measurable_const)
      have hT n : Measurable (T n) := measurable_rotateRingBlocks_family_coordinate i
      have hMap n : (μ n).map (T n) = periodicRadialRankCenteredLaw (left i) (s n) (z n) (r n i) :=
        map_familyLineAnchorLaw_centeredMatrix_coordinate left i (hSelect n)
          (periodicRadialRankLineIndex_rotateRingBlocks (left i) _ _ _)
      have hRead n : (μ n).real (U n i) =
          (periodicRadialRankCenteredLaw (left i) (s n) (z n) (r n i)).real (E n) := by
        change (μ n).real (T n ⁻¹' E n) = _
        rw [← map_measureReal_apply (hT n) (hE n), hMap n]
      simp_rw [hRead]
      exact hCircle δ hδ hδ' W L hW hL hN hScale z hz (q i) (fun n ↦ r n i)
        (hr.mono fun _ hn ↦ hn i) (left i) d hd
    have hSum : Tendsto (fun n ↦ ∑ i, (μ n).real (U n i)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hOne i)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hSum
    refine (measureReal_mono (s₂ := ⋃ i, U n i) ?_ (measure_ne_top _ _)).trans
      (measureReal_iUnion_fintype_le _)
    intro p hp
    apply mem_iUnion.mpr
    by_contra! h
    exact (not_lt_of_ge ((dist_pi_le_iff hd.le).mpr (fun i ↦ le_of_not_gt (h i)))) hp
  exact tendsto_pairObservationLaw_of_constant_second μ hF hG (poissonRadialFamilyMarkLaw q)
    (fun _ ↦ circleZeroProfileMark) (hSampled δ hδ hδ' W L hW hL hN hScale z hz k q r hr left) hNear

end NHBandPoisson
