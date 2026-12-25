module

public import NHBandPoisson.SeparatedRingOpenFixedWidthSingleProjectorBorelLaw
public import NHBandPoisson.FixedWidthDistinctBlockProjectorVariation
public import NHBandPoisson.ApproximateFixedFactorDiscreteLabels

/-! At fixed bandwidth, asymptotically distinct blocks yield independent
spherical projector marks and arbitrary Borel labels on their full array. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkSeparatedRingOpenRankMembershipFixedWidthDistinctProjectorBorelLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ d : ℕ, ∀ L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ (d + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (d + 1) ((d + 1) * L n)) atTop (𝓝 0) →
    ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
      (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
      Tendsto (fun n ↦ poissonObservationErrorScale (d + 1) ((d + 1) * L n) (2 * R n + 1)) atTop (𝓝 0) →
      (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∀ (B : C → ℕ → Set ℂ) (hB : ∀ c j, MeasurableSet (B c j)), (∀ c j, Bornology.IsBounded (B c j)) →
        ∀ (U : C → ℕ → Set ℂ) (hMembership : ∀ c j, MeasurableSet (U c j)),
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (d + 1) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((((d + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (d + 1) (z n))
        let v n c := z n + a n c / (s n : ℂ)
        let t n (native : Bool) c := if native then
          Real.sqrt (((((d + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (d + 1) (v n c)) else s n
        let μ n := matrixLaw (d + 1) (L n)
        ∀ {k : ℕ} (ordinaryOpen left : Fin k → Bool) (center : Fin k → C) (q : Fin k → ℕ)
          {b : ∀ n, Fin k → BandMatrix (d + 1) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
          (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
          Tendsto (fun n ↦ (μ n).real {x | ¬ Injective (fun j ↦ b n j x)}) atTop (𝓝 0) →
          let hG n := (measurable_spectralGeometryWithRankMembership hMembership).comp
            (measurable_ringOpenBothScaleSeparatedSpectralGeometry (W := d + 1) (L := L n) (t n) (v n) hB)
          let hR n j := measurable_periodicRadialRankLineIndex (W := d + 1) (L := L n)
            (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hM n := (hG n).prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left (hR n) (hb n))
          let X := RingOpenBothScaleRankMembershipGeometry C
          let Y := Fin k → Fin (d + 1) × Fin (d + 1) → ℂ
          let P := observationLaw (independentPlanarPoissonSampleLaw C)
            ((measurable_spectralGeometryWithRankMembership hMembership).comp
              (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB))
          let Q := sphericalProjectorFamilyWithGeometryLaw (d + 1) k P
          let ν : Measure (X × Y) := Q
          let H n := (observationLaw (μ n) (hM n)).map (fun p ↦ (p.1, fun j rs ↦ p.2 rs j))
          (∀ n (D : Set (X × Y)), |(H n : Measure (X × Y)).real D -
            (sphericalProjectorFamilyWithGeometryLaw (d + 1) k (observationLaw (μ n) (hG n)) :
              Measure (X × Y)).real D| ≤ (μ n).real {x | ¬ Injective (fun j ↦ b n j x)}) ∧
          Tendsto H atTop (𝓝 Q) ∧
          ∀ {m p u : ℕ} (counts : Fin m → (Bool × Bool) × C × ℕ)
            (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
            (A : Fin u → Set Y) (hA : ∀ j, MeasurableSet (A j)),
              let c := ringOpenSpectralCountMembershipReadout counts memberships
              let label := Prod.map c (finiteBorelMembershipReadout A)
              let hLabel := (continuous_ringOpenSpectralCountMembershipReadout counts memberships).measurable.prodMap
                (measurable_finiteBorelMembershipReadout hA)
              TendstoUniformly (fun n E ↦ ((H n : Measure (X × Y)).map label).real E)
                (fun E ↦ (ν.map label).real E) atTop ∧
              ∀ E : Set (((Fin m → ℕ) × (Fin p → Bool)) × (Fin u → Bool)), 0 < ν.real (label ⁻¹' E) →
                (∀ᶠ n in atTop, 0 < (H n : Measure (X × Y)).real (label ⁻¹' E)) ∧
                Tendsto (fun n ↦ conditionedObservationLaw (H n : Measure (X × Y))
                  (measurable_id.prodMk hLabel) (label ⁻¹' E))
                  atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hLabel) (label ⁻¹' E)))

set_option maxHeartbeats 15000000 in
theorem bulkSeparatedRingOpenRankMembershipFixedWidthDistinctProjectorBorelLaw_of_coupling
    (hCoupling : BulkSeparatedRingOpenBothScaleRankMembershipCoupling.{u}) :
    BulkSeparatedRingOpenRankMembershipFixedWidthDistinctProjectorBorelLaw.{u} := by
  intro δ hδ hδ' d L hL hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb U hMembership
    _ _ s v t μ k ordinaryOpen left center q b hb hbInv hDistinct hG hR hM X Y P Q ν H
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  have hGeom := tendsto_ringOpenBothScaleRankMembershipGeometryLaw hCoupling hδ hδ'
    (fun _ ↦ d + 1) L (fun _ ↦ by omega) hL hN hScale a R hR₀ hA hGrowth hSep z hz hB hBb hMembership
  let rank n j := periodicRadialRankLineIndex (W := d + 1) (L := L n)
    (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
  have hRankInv n j (V : BlockUnitaryFamily (d + 1) (L n)) (x : BandMatrix (d + 1) (L n)) :
      rank n j (unitaryBlockConjugation V x) = rank n j x :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (t n true (center j)) (v n (center j))
      (rankIndexWithFallback (Fintype.card (Site (d + 1) (L n))) (q j)) V x
  have hGeomInv n (V : BlockUnitaryFamily (d + 1) (L n)) (x : BandMatrix (d + 1) (L n)) :
      spectralGeometryWithRankMembership U
        (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B (unitaryBlockConjugation V x)) =
      spectralGeometryWithRankMembership U (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B x) :=
    congrArg (spectralGeometryWithRankMembership U)
      (ringOpenBothScaleSeparatedSpectralGeometry_unitaryBlockConjugation (t n) (v n) B V x)
  let M : ProbabilityMeasure Y := ⟨sphericalProjectorFamilyLaw (d + 1) k, inferInstance⟩
  let G n := observationLaw (μ n) (hG n)
  let F (q : ProbabilityMeasure X) := q.prod M
  have hF : Continuous F := ProbabilityMeasure.continuous_prod.comp
    (continuous_id.prodMk continuous_const)
  have hBound n (D : Set (X × Y)) :
      |(H n : Measure (X × Y)).real D - (F (G n) : Measure (X × Y)).real D| ≤
        (μ n).real {x | ¬ Injective (fun j ↦ b n j x)} :=
    abs_real_fixedWidthRingOpenProjectorFamily_sub_product (hL n) ordinaryOpen left
      (hR n) (hRankInv n) (hb n) (hbInv n) (hG n) (hGeomInv n) D
  have hVar : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ D : Set (X × Y), MeasurableSet D →
      |(H n : Measure (X × Y)).real D - (F (G n) : Measure (X × Y)).real D| < ε := by
    intro ε hε
    filter_upwards [hDistinct.eventually (Iio_mem_nhds hε)] with n hn D _
    exact (hBound n D).trans_lt hn
  have hProd : Tendsto (fun n ↦ F (G n)) atTop (𝓝 Q) := hF.continuousAt.tendsto.comp hGeom
  have hWeak := tendsto_probabilityMeasure_of_tendsto_of_eventVariation H (fun n ↦ F (G n)) Q hProd hVar
  refine ⟨hBound, hWeak, ?_⟩
  intro m p u counts memberships A hA c label hLabel
  exact tendsto_discreteLabelLaw_of_approximateFixedFactor H G P hGeom M hVar
    (continuous_ringOpenSpectralCountMembershipReadout counts memberships) (measurable_finiteBorelMembershipReadout hA)

end NHBandPoisson
