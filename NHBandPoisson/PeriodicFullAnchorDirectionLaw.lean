module

public import NHBandPoisson.PeriodicAnchorProfileUnitary
public import NHBandPoisson.PeriodicRadialAnchorDirectionLimits

/-! Directions at finitely many distinct radial ranks factor in the limit
from the entire ordered and vague sampled-anchor profile observation. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k : ℕ} {Y : Type*} [MeasurableSpace Y]

local notation "Index" => Fin (Fintype.card (Site W L))

def fullAnchorRankShares [NeZero L] (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (p : FullAnchorInput W L) : Fin k → Fin W → ℝ :=
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  familyAnchorCoordinateShares left select (readFullRankAnchorSubfamily left s z r p)

theorem measurable_fullAnchorRankShares [NeZero L] (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measurable (fullAnchorRankShares left s z r) :=
  (measurable_familyAnchorCoordinateShares left (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))).comp
    (measurable_readFullRankAnchorSubfamily left s z r)

def periodicProjectedFullAnchorDirectionLaw [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D) :
    ProbabilityMeasure (SampledAnchorProfileJointObservation × Y) :=
  observationLaw (fullOrientedLineAnchorLaw W L)
    ((measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
      (hD.comp (measurable_fullAnchorRankShares left s z r)))

theorem abs_periodicProjectedFullAnchorDirectionLaw_sub_product_le [NeZero L] [NeZero (Fintype.card (Site W L))]
    (hW : 0 < W) (hL : 4 ≤ L) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (hr : Injective (fun i ↦ (left i, r i))) {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D)
    {B : Set (SampledAnchorProfileJointObservation × Y)} (hB : MeasurableSet B) :
    |(periodicProjectedFullAnchorDirectionLaw left s z r hD : Measure _).real B -
      ((observationLaw (fullOrientedLineAnchorLaw W L) (measurable_periodicSampledAnchorProfileJointObservation s z)).prod
        (observationLaw (sphericalFamilyCoordinateShareLaw W k) hD) : Measure _).real B| ≤
      (periodicSampledRadialFamilyMarkLaw left s z r : Measure _).real (radialFamilyLocationCollision k) := by
  let μ := fullOrientedLineAnchorLaw W L
  let ρ := sphericalFamilyCoordinateShareLaw W k
  let R := periodicSampledAnchorProfileJointObservation (W := W) (L := L) s z
  let S := fullAnchorRankShares left s z r
  have hR := measurable_periodicSampledAnchorProfileJointObservation (W := W) (L := L) s z
  have hS := measurable_fullAnchorRankShares left s z r
  let T : (SampledAnchorProfileJointObservation × (Fin k → Fin W → ℝ)) → _ := Prod.map id D
  have hT : Measurable T := measurable_id.prodMap hD
  change |(μ.map (fun p ↦ (R p, D (S p)))).real B - ((μ.map R).prod (ρ.map D)).real B| ≤ _
  have hM : μ.map (fun p ↦ (R p, D (S p))) = (μ.map (fun p ↦ (R p, S p))).map T :=
    (Measure.map_map hT (hR.prodMk hS)).symm
  have hN : (μ.map R).prod (ρ.map D) = ((μ.map R).prod ρ).map T := by
    change _ = ((μ.map R).prod ρ).map (Prod.map id D)
    rw [← Measure.map_prod_map _ _ measurable_id hD, Measure.map_id]
  rw [hM, hN, map_measureReal_apply hT hB, map_measureReal_apply hT hB,
    periodicSampledRadialFamilyMarkLaw_locationCollision_real]
  exact abs_fullAnchorRankDirections_real_law_sub_prod_le_collision hW hL left s z r hr
    hR (periodicSampledAnchorProfileJointObservation_unitary s z) (hT hB)

set_option maxHeartbeats 1000000 in
theorem tendsto_periodicProjectedFullAnchorDirectionLaw
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (q : Fin k → ℕ) (hq : Injective q) (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i) (left : Fin k → Bool)
    {D : ∀ n, (Fin k → Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) {Q : ProbabilityMeasure Y}
    (hQ : Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)) atTop (𝓝 Q)) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
      fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ periodicProjectedFullAnchorDirectionLaw left (s n) (z n) (r n) (hD n))
      atTop (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod Q)) := by
  intro _ _ s
  let P n := periodicProjectedFullAnchorDirectionLaw left (s n) (z n) (r n) (hD n)
  let H n := observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
    (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n))
  let K n := observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)
  let Hlimit := observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation
  have hH : Tendsto H atTop (𝓝 Hlimit) := hFull δ hδ hδ' W L hW hL hN hScale z hz
  have hProd : Tendsto (fun n ↦ (H n).prod (K n)) atTop (𝓝 (Hlimit.prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hH.prodMk_nhds hQ)
  have hCollision := tendsto_zero_radialFamilyLocationCollision_of_weak hq
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz k q r hr left)
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation P _ _ hProd
  intro ε hε
  filter_upwards [hr, hCollision.eventually (gt_mem_nhds hε)] with n hn hSmall
  have hInjective : Injective (fun i ↦ (left i, r n i)) := by
    intro i j hij
    apply hq
    exact (hn i).symm.trans ((congrArg (fun p ↦ p.2.val) hij).trans (hn j))
  intro B hB
  exact (abs_periodicProjectedFullAnchorDirectionLaw_sub_product_le (hW n) (hL n) left (s n) (z n) (r n)
    hInjective (hD n) hB).trans_lt hSmall

end NHBandPoisson
