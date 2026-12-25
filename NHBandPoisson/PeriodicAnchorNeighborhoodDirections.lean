module

public import NHBandPoisson.FamilyBlockDirectionVariation
public import NHBandPoisson.FamilyCircularAnchorSeparation
public import NHBandPoisson.PeriodicAnchorProfileUnitary

/-! At finitely many sampled ranks, the spherical share arrays inside
vanishing-fraction cyclic neighborhoods are asymptotically independent. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def anchorNeighborhoodBlocks (radius : ℕ) (a : Fin k → Fin L)
    (p : Fin k × Fin (2 * radius + 1)) : Fin L :=
  cyclicBlockBallIndex (a p.1) radius p.2

def fullRankNeighborhoodShares (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (radius : ℕ) (p : FullAnchorInput W L) : Fin k × Fin (2 * radius + 1) → Fin W → ℝ :=
  familyBlockCoordinateShares left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i))
    Prod.fst (anchorNeighborhoodBlocks radius) (readFullRankAnchorSubfamily left s z r p)

theorem measurable_fullRankNeighborhoodShares (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (radius : ℕ) :
    Measurable (fullRankNeighborhoodShares left s z r radius) :=
  (measurable_familyBlockCoordinateShares left
    (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i)) Prod.fst
      (anchorNeighborhoodBlocks radius)).comp (measurable_readFullRankAnchorSubfamily left s z r)

def periodicRankNeighborhoodDirectionLaw {Y : Type*} [MeasurableSpace Y]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (radius : ℕ)
    {R : FullAnchorInput W L → Y} (hR : Measurable R) :
    ProbabilityMeasure (Y × ((Fin k × Fin (2 * radius + 1)) → Fin W → ℝ)) :=
  observationLaw (fullOrientedLineAnchorLaw W L)
    (hR.prodMk (measurable_fullRankNeighborhoodShares left s z r radius))

theorem measureReal_anchorNeighborhoodCollision_le_circleNear
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (radius : ℕ)
    (hSmall : 2 * radius + 1 ≤ L) :
    (familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i))).real
      {p | ¬Injective (anchorNeighborhoodBlocks radius p.2)} ≤
      (periodicSampledRadialFamilyMarkLaw left s z r : Measure (RadialFamilyMarks k)).real
        (radialFamilyCircleNear k ((2 * (radius : ℝ)) / (L : ℝ))) := by
  let μ := familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_familyLineAnchorLaw left
    (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))
  let F := periodicSampledRadialFamilyMarks left s z r
  let E := radialFamilyCircleNear k ((2 * (radius : ℝ)) / (L : ℝ))
  have hE : MeasurableSet E := (isClosed_radialFamilyCircleNear k _).measurableSet
  have hF : Measurable F := measurable_periodicSampledRadialFamilyMarks left s z r
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  change μ.real _ ≤ (μ.map F).real E
  rw [map_measureReal_apply hF hE]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro p hp
  change ¬Injective (anchorNeighborhoodBlocks radius p.2) at hp
  have hBad : ∃ i j : Fin k, i ≠ j ∧ cyclicBlockDistance (p.2 i) (p.2 j) ≤ 2 * radius := by
    by_contra! h
    exact hp (injective_familyCyclicBlockBallIndex p.2 hSmall h)
  obtain ⟨i, j, hij, hd⟩ := hBad
  change F p ∈ E
  refine mem_iUnion.mpr ⟨⟨(i, j), hij⟩, ?_⟩
  change circleLocationDistance (blockCoordinate (p.2 i)) (blockCoordinate (p.2 j)) ≤ _
  rw [circleLocationDistance_blockCoordinate]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd) hL.le

theorem abs_periodicRankNeighborhoodDirectionLaw_sub_product_le {Y : Type*} [MeasurableSpace Y]
    (hW : 0 < W) (hL : 4 ≤ L) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (hr : Injective (fun i ↦ (left i, r i))) (radius : ℕ) (hSmall : 2 * radius + 1 ≤ L)
    {R : FullAnchorInput W L → Y} (hR : Measurable R)
    (hRInv : ∀ U p, R (unitaryFamilyAnchorInput U p) = R p)
    {B : Set (Y × ((Fin k × Fin (2 * radius + 1)) → Fin W → ℝ))} (hB : MeasurableSet B) :
    |(periodicRankNeighborhoodDirectionLaw left s z r radius hR : Measure _).real B -
      (((fullOrientedLineAnchorLaw W L).map R).prod
        (Measure.pi (fun _ : Fin k × Fin (2 * radius + 1) ↦ sphericalCoordinateShareLaw W))).real B| ≤
      (periodicSampledRadialFamilyMarkLaw left s z r : Measure (RadialFamilyMarks k)).real
        (radialFamilyCircleNear k ((2 * (radius : ℝ)) / (L : ℝ))) := by
  have h := abs_fullAnchorRankBlockDirections_real_law_sub_prod_le_collision hW hL left s z r hr
    Prod.fst (anchorNeighborhoodBlocks radius) hR hRInv hB
  exact h.trans (measureReal_anchorNeighborhoodCollision_le_circleNear left s z r radius hSmall)

omit [NeZero L] in
set_option maxHeartbeats 1200000 in
theorem eventually_periodicRankNeighborhoodDirectionVariation
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (q : Fin k → ℕ) (hq : Injective q) (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i) (left : Fin k → Bool)
    (radius : ℕ → ℕ) (hRadius : Tendsto (fun n ↦ (2 * (radius n : ℝ)) / (L n : ℝ)) atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, 2 * radius n + 1 ≤ L n)
    (R : ∀ n, FullAnchorInput (W n) (L n) → Y n) (hR : ∀ n, Measurable (R n))
    (hRInv : ∀ n U p, R n (unitaryFamilyAnchorInput U p) = R n p) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ B : Set (Y n × ((Fin k × Fin (2 * radius n + 1)) → Fin (W n) → ℝ)), MeasurableSet B →
        |(periodicRankNeighborhoodDirectionLaw left (s n) (z n) (r n) (radius n) (hR n) : Measure _).real B -
          (((fullOrientedLineAnchorLaw (W n) (L n)).map (R n)).prod
            (Measure.pi (fun _ : Fin k × Fin (2 * radius n + 1) ↦ sphericalCoordinateShareLaw (W n)))).real B| < ε := by
  intro _ s ε hε
  have hClose := tendsto_real_radialFamilyCircleNear_of_weak hq
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz k q r hr left) hRadius
  filter_upwards [hr, hSmall, hClose.eventually (gt_mem_nhds hε)] with n hn hRSmall hNear
  have hInj : Injective (fun i ↦ (left i, r n i)) := by
    intro i j hij
    apply hq
    exact (hn i).symm.trans ((congrArg (fun p ↦ p.2.val) hij).trans (hn j))
  intro B hB
  exact (abs_periodicRankNeighborhoodDirectionLaw_sub_product_le (hW n) (hL n) left (s n) (z n)
    (r n) hInj (radius n) hRSmall (hR n) (hRInv n) hB).trans_lt hNear

end NHBandPoisson
