module

public import NHBandPoisson.PeriodicAnchorCollisionLimit

/-! At distinct microscopic ranks, the within-block shares at
sampled maximizing anchors become independent of spectral locations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k : ℕ}

local notation "Index" => Fin (Fintype.card (Site W L))

theorem periodicSampledRadialFamilyMarks_unitary (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (U : BlockUnitaryFamily W L) (p : FamilyAnchorInput (Fin k) W L) :
    periodicSampledRadialFamilyMarks left s z r (unitaryFamilyAnchorInput U p) =
      periodicSampledRadialFamilyMarks left s z r p := by
  funext i
  change ((periodicNearestMarkedPoint false (left i) s z (unitaryBlockConjugation U p.1) (r i).val).1,
    blockCoordinate (p.2 i)) = ((periodicNearestMarkedPoint false (left i) s z p.1 (r i).val).1, blockCoordinate (p.2 i))
  simp only [periodicNearestBarycenterPoint_eq_selectedIndex, periodicRadialRankLineIndex_unitaryBlockConjugation,
    periodicLocationPoints_fst_unitaryBlockConjugation]

variable [NeZero L]

def periodicRadialAnchorDirectionJointMeasure (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measure (RadialFamilyMarks k × (Fin k → Fin W → ℝ)) :=
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  (familyLineAnchorLaw left select).map
    (fun p ↦ (periodicSampledRadialFamilyMarks left s z r p, familyAnchorCoordinateShares left select p))

def periodicRadialAnchorDirectionProductMeasure (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measure (RadialFamilyMarks k × (Fin k → Fin W → ℝ)) :=
  (periodicSampledRadialFamilyMarkLaw left s z r : Measure (RadialFamilyMarks k)).prod
    (Measure.pi (fun _ : Fin k ↦ sphericalCoordinateShareLaw W))

theorem abs_periodicRadialAnchorDirectionJoint_real_sub_product_le
    (hW : 0 < W) (hL : 4 ≤ L) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    {B : Set (RadialFamilyMarks k × (Fin k → Fin W → ℝ))} (hB : MeasurableSet B) :
    |(periodicRadialAnchorDirectionJointMeasure left s z r).real B -
      (periodicRadialAnchorDirectionProductMeasure left s z r).real B| ≤
      (periodicSampledRadialFamilyMarkLaw left s z r : Measure (RadialFamilyMarks k)).real
        (radialFamilyLocationCollision k) := by
  rw [periodicSampledRadialFamilyMarkLaw_locationCollision_real]
  exact abs_familyAnchorDirections_real_law_sub_prod_le_collision hW hL left
    (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))
    (fun U i A ↦ periodicRadialRankLineIndex_unitaryBlockConjugation (left i) s z (r i) U A)
    (periodicSampledRadialFamilyMarks left s z r) (measurable_periodicSampledRadialFamilyMarks left s z r)
    (periodicSampledRadialFamilyMarks_unitary left s z r) hB

omit [NeZero L] in
def BulkPeriodicRadialAnchorDirectionVariation : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ B : Set (RadialFamilyMarks k × (Fin k → Fin (W n) → ℝ)), MeasurableSet B →
            |(periodicRadialAnchorDirectionJointMeasure left (s n) (z n) (r n)).real B -
              (periodicRadialAnchorDirectionProductMeasure left (s n) (z n) (r n)).real B| < ε

omit [NeZero L] in
theorem bulkPeriodicRadialAnchorDirectionVariation_of_markLaw (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicRadialAnchorDirectionVariation := by
  intro δ hδ hδ' W L hW hL hN hScale z hz k q hq r hr left
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  have hT := tendsto_zero_radialFamilyLocationCollision_of_weak hq
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz k q r hr left)
  intro _ _ ε hε
  filter_upwards [(tendsto_order.mp hT).2 ε hε] with n hn
  intro B hB
  exact (abs_periodicRadialAnchorDirectionJoint_real_sub_product_le (hW n) (hL n) left (s n) (z n) (r n) hB).trans_lt hn

end NHBandPoisson
