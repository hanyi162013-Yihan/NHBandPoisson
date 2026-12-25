module

public import NHBandPoisson.PeriodicFullAnchorDirectionLimits
public import NHBandPoisson.WeakConvergenceOrderedPrefixes

/-! With one prescribed orientation per radial rank, the entire ordered
array of within-block directions has a product weak limit independent of
the ordered and vague sampled-anchor profile observation. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} {Y : Type*} [MeasurableSpace Y]

local notation "Index" => Fin (Fintype.card (Site W L))

def fullOrderedAnchorShares [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) (q : ℕ) : Fin W → ℝ :=
  let r := rankIndexWithFallback (Fintype.card (Site W L)) q
  fullAnchorRankShares (fun _ : Fin 1 ↦ left q) s z (fun _ ↦ r) p 0

theorem measurable_fullOrderedAnchorShares [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    Measurable (fullOrderedAnchorShares (W := W) (L := L) left s z) :=
  Measurable.of_eval fun q ↦ (measurable_pi_apply (0 : Fin 1)).comp
    (measurable_fullAnchorRankShares (fun _ : Fin 1 ↦ left q) s z (fun _ ↦ rankIndexWithFallback _ q))

def periodicProjectedOrderedAnchorDirectionLaw [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    ProbabilityMeasure (SampledAnchorProfileJointObservation × (ℕ → Y)) :=
  observationLaw (fullOrientedLineAnchorLaw W L)
    ((measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
      (Measurable.of_eval fun q ↦ hD.comp ((measurable_pi_apply q).comp (measurable_fullOrderedAnchorShares left s z))))

def iidOrderedAnchorDirectionLaw (Q : ProbabilityMeasure Y) : ProbabilityMeasure (ℕ → Y) :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure Y)), inferInstance⟩

def iidAnchorDirectionPrefixLaw (m : ℕ) (Q : ProbabilityMeasure Y) : ProbabilityMeasure (Fin m → Y) :=
  ⟨Measure.pi (fun _ : Fin m ↦ (Q : Measure Y)), inferInstance⟩

theorem map_iidOrderedAnchorDirectionLaw_prefix (m : ℕ) (Q : ProbabilityMeasure Y) :
    (iidOrderedAnchorDirectionLaw Q).map (fun x i : _ ↦ x (i : Fin m).val) =
      iidAnchorDirectionPrefixLaw m Q := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure Y))).map (fun x (i : Fin m) ↦ x i.val) =
    Measure.pi (fun _ : Fin m ↦ (Q : Measure Y))
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

theorem map_periodicProjectedOrderedAnchorDirectionLaw_prefix [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) (m : ℕ) {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    (periodicProjectedOrderedAnchorDirectionLaw (L := L) left s z hD).map (readOrderedPrefix m) =
      periodicProjectedFullAnchorDirectionLaw (W := W) (L := L) (fun i : Fin m ↦ left i.val) s z
        (fun i ↦ rankIndexWithFallback _ i.val)
        (Measurable.of_eval fun i : Fin m ↦ hD.comp (measurable_pi_apply i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := fullOrientedLineAnchorLaw W L
  let R := periodicSampledAnchorProfileJointObservation (W := W) (L := L) s z
  let F (p : FullAnchorInput W L) := (R p, fun q ↦ D (fullOrderedAnchorShares left s z p q))
  have hF : Measurable F := (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
    (Measurable.of_eval fun q ↦ hD.comp ((measurable_pi_apply q).comp (measurable_fullOrderedAnchorShares left s z)))
  have hM : Measurable (readOrderedPrefix (X := SampledAnchorProfileJointObservation) (Y := Y) m) :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp measurable_snd)
  change (μ.map F).map (readOrderedPrefix m) = _
  rw [Measure.map_map hM hF]
  rfl

theorem map_poissonFullAnchor_iidOrderedDirectionLaw_prefix (m : ℕ) (Q : ProbabilityMeasure Y) :
    ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidOrderedAnchorDirectionLaw Q)).map (readOrderedPrefix m) =
      (observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidAnchorDirectionPrefixLaw m Q) := by
  let P := observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation
  let f (x : ℕ → Y) (i : Fin m) := x i.val
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hid : P.map id = P := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  have hPrefix : (iidOrderedAnchorDirectionLaw Q).map f = iidAnchorDirectionPrefixLaw m Q :=
    map_iidOrderedAnchorDirectionLaw_prefix m Q
  change (P.prod (iidOrderedAnchorDirectionLaw Q)).map (Prod.map id f) = P.prod _
  rw [← ProbabilityMeasure.map_prod_map P (iidOrderedAnchorDirectionLaw Q) measurable_id hf, hid, hPrefix]

set_option maxHeartbeats 1200000 in
theorem tendsto_periodicProjectedOrderedAnchorDirectionLaw
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (left : ℕ → Bool)
    {D : ∀ n, (Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) {Q : ProbabilityMeasure Y}
    (hQ : ∀ m, Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
      (Measurable.of_eval fun i : Fin m ↦ (hD n).comp (measurable_pi_apply i)))
      atTop (𝓝 (iidAnchorDirectionPrefixLaw m Q))) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
      fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ periodicProjectedOrderedAnchorDirectionLaw (L := L n) left (s n) (z n) (hD n))
      atTop (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidOrderedAnchorDirectionLaw Q))) := by
  intro _ _ s
  apply tendsto_probabilityMeasure_of_orderedPrefixes
  intro m
  simp_rw [map_periodicProjectedOrderedAnchorDirectionLaw_prefix, map_poissonFullAnchor_iidOrderedDirectionLaw_prefix]
  have hr : ∀ᶠ n in atTop, ∀ i : Fin m,
      (rankIndexWithFallback (Fintype.card (Site (W n) (L n))) i.val).val = i.val := by
    filter_upwards [hN.eventually_ge_atTop m] with n hn i
    apply rankIndexWithFallback_val_eq
    rw [card_site]
    exact i.isLt.trans_le hn
  exact tendsto_periodicProjectedFullAnchorDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    Fin.val Fin.val_injective (fun _ i ↦ rankIndexWithFallback _ i.val) hr (fun i ↦ left i.val)
    (fun n ↦ Measurable.of_eval fun i ↦ (hD n).comp (measurable_pi_apply i)) (hQ m)

end NHBandPoisson
