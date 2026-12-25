module

public import NHBandPoisson.PeriodicFullAnchorCountDirectionLaw

/-! The countable direction array converges jointly with the full marked
spectrum and the counts in any finite family of bounded Borel windows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L m : ℕ} {Y : Type*} [MeasurableSpace Y]

def periodicOrderedAnchorCountDirectionObservation [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ) (D : (Fin W → ℝ) → Y)
    (p : FullAnchorInput W L) : SampledAnchorProfileCountObservation m × (ℕ → Y) :=
  (periodicSampledAnchorProfileCountObservation s z B p, fun q ↦ D (fullOrderedAnchorShares left s z p q))

theorem measurable_periodicOrderedAnchorCountDirectionObservation
    [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    Measurable (periodicOrderedAnchorCountDirectionObservation (L := L) left s z B D) :=
  (measurable_periodicSampledAnchorProfileCountObservation s z hB).prodMk
    (Measurable.of_eval fun q ↦ hD.comp ((measurable_pi_apply q).comp
      (measurable_fullOrderedAnchorShares (W := W) (L := L) left s z)))

def periodicProjectedOrderedAnchorCountDirectionLaw [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    ProbabilityMeasure (SampledAnchorProfileCountObservation m × (ℕ → Y)) :=
  observationLaw (fullOrientedLineAnchorLaw W L)
    (measurable_periodicOrderedAnchorCountDirectionObservation left s z hB hD)

theorem map_periodicProjectedOrderedAnchorCountDirectionLaw_prefix
    [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (k : ℕ) {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    (periodicProjectedOrderedAnchorCountDirectionLaw (L := L) left s z hB hD).map (readOrderedPrefix k) =
      periodicProjectedFullAnchorCountDirectionLaw (W := W) (L := L) (fun i : Fin k ↦ left i.val) s z
        (fun i ↦ rankIndexWithFallback _ i.val) hB
        (Measurable.of_eval fun i : Fin k ↦ hD.comp (measurable_pi_apply i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := fullOrientedLineAnchorLaw W L
  let R := periodicSampledAnchorProfileCountObservation (W := W) (L := L) s z B
  let F (p : FullAnchorInput W L) := (R p, fun q ↦ D (fullOrderedAnchorShares left s z p q))
  have hR : Measurable R := measurable_periodicSampledAnchorProfileCountObservation s z hB
  have hF : Measurable F := hR.prodMk
    (Measurable.of_eval fun q ↦ hD.comp ((measurable_pi_apply q).comp (measurable_fullOrderedAnchorShares left s z)))
  have hM : Measurable (readOrderedPrefix (X := SampledAnchorProfileCountObservation m) (Y := Y) k) :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp measurable_snd)
  change (μ.map F).map (readOrderedPrefix k) = _
  rw [Measure.map_map hM hF]
  rfl

theorem map_prod_iidOrderedAnchorDirectionLaw_prefix {X : Type*} [MeasurableSpace X]
    (k : ℕ) (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) :
    (P.prod (iidOrderedAnchorDirectionLaw Q)).map (readOrderedPrefix k) =
      P.prod (iidAnchorDirectionPrefixLaw k Q) := by
  let f (x : ℕ → Y) (i : Fin k) := x i.val
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hid : P.map id = P := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  have hPrefix : (iidOrderedAnchorDirectionLaw Q).map f = iidAnchorDirectionPrefixLaw k Q :=
    map_iidOrderedAnchorDirectionLaw_prefix k Q
  change (P.prod (iidOrderedAnchorDirectionLaw Q)).map (Prod.map id f) = _
  rw [← ProbabilityMeasure.map_prod_map P (iidOrderedAnchorDirectionLaw Q) measurable_id hf, hid, hPrefix]

set_option maxHeartbeats 1400000 in
theorem tendsto_periodicProjectedOrderedAnchorCountDirectionLaw
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (left : ℕ → Bool)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    {D : ∀ n, (Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) {Q : ProbabilityMeasure Y}
    (hQ : ∀ k, Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) k)
      (Measurable.of_eval fun i : Fin k ↦ (hD n).comp (measurable_pi_apply i)))
      atTop (𝓝 (iidAnchorDirectionPrefixLaw k Q))) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
      fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ periodicProjectedOrderedAnchorCountDirectionLaw (L := L n) left (s n) (z n) hB (hD n))
      atTop (𝓝 ((observationLaw MarkedPoissonSample.law (measurable_poissonSampledAnchorProfileCountObservation hB)).prod
        (iidOrderedAnchorDirectionLaw Q))) := by
  intro _ _ s
  apply tendsto_probabilityMeasure_of_orderedPrefixes
  intro k
  simp_rw [map_periodicProjectedOrderedAnchorCountDirectionLaw_prefix, map_prod_iidOrderedAnchorDirectionLaw_prefix]
  have hr : ∀ᶠ n in atTop, ∀ i : Fin k,
      (rankIndexWithFallback (Fintype.card (Site (W n) (L n))) i.val).val = i.val := by
    filter_upwards [hN.eventually_ge_atTop k] with n hn i
    apply rankIndexWithFallback_val_eq
    rw [card_site]
    exact i.isLt.trans_le hn
  exact tendsto_periodicProjectedFullAnchorCountDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    Fin.val Fin.val_injective (fun _ i ↦ rankIndexWithFallback _ i.val) hr (fun i ↦ left i.val) hB hBb
    (fun n ↦ Measurable.of_eval fun i ↦ (hD n).comp (measurable_pi_apply i)) (hQ k)

end NHBandPoisson
