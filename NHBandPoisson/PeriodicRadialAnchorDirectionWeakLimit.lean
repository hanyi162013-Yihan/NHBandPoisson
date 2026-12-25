module

public import NHBandPoisson.PeriodicRadialAnchorDirectionVariation
public import NHBandPoisson.ObservationVariationWeakLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Every fixed-dimensional observation of the within-block shares
inherits a product weak limit from its spherical reference law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k : ℕ}

def sphericalFamilyCoordinateShareLaw (W k : ℕ) : Measure (Fin k → Fin W → ℝ) :=
  Measure.pi (fun _ : Fin k ↦ sphericalCoordinateShareLaw W)

instance (W k : ℕ) : IsProbabilityMeasure (sphericalFamilyCoordinateShareLaw W k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin k ↦ sphericalCoordinateShareLaw W)))

variable {Y : Type*} [MeasurableSpace Y] [NeZero L]

def periodicProjectedRadialAnchorDirectionLaw
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site W L)))
    {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D) :
    ProbabilityMeasure (RadialFamilyMarks k × Y) :=
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  let hSelect i := measurable_periodicRadialRankLineIndex (left i) s z (r i)
  let : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
    isProbabilityMeasure_familyLineAnchorLaw left hSelect
  observationLaw (familyLineAnchorLaw left select) ((measurable_periodicSampledRadialFamilyMarks left s z r).prodMk
    (hD.comp (measurable_familyAnchorCoordinateShares left hSelect)))

theorem toMeasure_periodicProjectedRadialAnchorDirectionLaw
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site W L)))
    {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D) :
    (periodicProjectedRadialAnchorDirectionLaw left s z r hD : Measure (RadialFamilyMarks k × Y)) =
      (periodicRadialAnchorDirectionJointMeasure left s z r).map (Prod.map id D) := by
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  let G (p : FamilyAnchorInput (Fin k) W L) :=
    (periodicSampledRadialFamilyMarks left s z r p, familyAnchorCoordinateShares left select p)
  have hG : Measurable G := (measurable_periodicSampledRadialFamilyMarks left s z r).prodMk
    (measurable_familyAnchorCoordinateShares left (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i)))
  change (familyLineAnchorLaw left select).map (Prod.map id D ∘ G) = ((familyLineAnchorLaw left select).map G).map _
  rw [Measure.map_map (measurable_id.prodMap hD) hG]

theorem toMeasure_periodicProjectedRadialAnchorDirectionProductLaw
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site W L)))
    {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D) :
    ((periodicSampledRadialFamilyMarkLaw left s z r).prod
      (observationLaw (sphericalFamilyCoordinateShareLaw W k) hD) : Measure (RadialFamilyMarks k × Y)) =
      (periodicRadialAnchorDirectionProductMeasure left s z r).map (Prod.map id D) := by
  change ((periodicSampledRadialFamilyMarkLaw left s z r : Measure (RadialFamilyMarks k)).prod
    ((sphericalFamilyCoordinateShareLaw W k).map D)) =
    ((periodicSampledRadialFamilyMarkLaw left s z r : Measure (RadialFamilyMarks k)).prod
      (sphericalFamilyCoordinateShareLaw W k)).map _
  rw [← Measure.map_prod_map _ _ measurable_id hD, Measure.map_id]

omit [NeZero L] in
theorem tendsto_periodicProjectedRadialAnchorDirectionLaw
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) (hVar : BulkPeriodicRadialAnchorDirectionVariation)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (q : Fin k → ℕ) (hq : Injective q) (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i) (left : Fin k → Bool)
    {D : ∀ n, (Fin k → Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) {Q : ProbabilityMeasure Y}
    (hQ : Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)) atTop (𝓝 Q)) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ periodicProjectedRadialAnchorDirectionLaw left (s n) (z n) (r n) (hD n))
      atTop (𝓝 ((poissonRadialFamilyMarkLaw q).prod Q)) := by
  intro _ s
  let P n := periodicProjectedRadialAnchorDirectionLaw left (s n) (z n) (r n) (hD n)
  let H n := periodicSampledRadialFamilyMarkLaw left (s n) (z n) (r n)
  let K n := observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)
  have hH : Tendsto H atTop (𝓝 (poissonRadialFamilyMarkLaw q)) :=
    hWeak δ hδ hδ' W L hW hL hN hScale z hz k q r hr left
  have hProd : Tendsto (fun n ↦ (H n).prod (K n)) atTop (𝓝 ((poissonRadialFamilyMarkLaw q).prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hH.prodMk_nhds hQ)
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation P _ _ hProd
  intro ε hε
  have hE := hVar δ hδ hδ' W L hW hL hN hScale z hz k q hq r hr left ε hε
  filter_upwards [hE] with n hn
  intro B hB
  have hF : Measurable (Prod.map id (D n) : (RadialFamilyMarks k × (Fin k → Fin (W n) → ℝ)) → _) :=
    measurable_id.prodMap (hD n)
  change |(P n : Measure (RadialFamilyMarks k × Y)).real B -
    ((H n).prod (K n) : Measure (RadialFamilyMarks k × Y)).real B| < ε
  rw [show (P n : Measure (RadialFamilyMarks k × Y)) = _ from
      toMeasure_periodicProjectedRadialAnchorDirectionLaw left (s n) (z n) (r n) (hD n),
    show ((H n).prod (K n) : Measure (RadialFamilyMarks k × Y)) = _ from
      toMeasure_periodicProjectedRadialAnchorDirectionProductLaw left (s n) (z n) (r n) (hD n),
    measureReal_def, measureReal_def, Measure.map_apply hF hB, Measure.map_apply hF hB,
    ← measureReal_def, ← measureReal_def]
  exact hn _ (hF hB)

end NHBandPoisson
