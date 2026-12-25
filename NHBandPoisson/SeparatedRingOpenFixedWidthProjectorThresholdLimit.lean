module

public import NHBandPoisson.SeparatedRingOpenFixedWidthEigenlineProjectorLimit
public import NHBandPoisson.FixedWidthEigenlineProjectorThresholds

/-! Finite spectral labels and projector entry thresholds may be used
together to condition the fixed-width joint Poisson projector limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkSeparatedRingOpenRankMembershipFixedWidthProjectorThresholdSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ d : ℕ, ∀ L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ (d + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (d + 2) ((d + 2) * L n)) atTop (𝓝 0) →
    ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
      (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
      Tendsto (fun n ↦ poissonObservationErrorScale (d + 2) ((d + 2) * L n) (2 * R n + 1)) atTop (𝓝 0) →
      (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∀ (B : C → ℕ → Set ℂ) (hB : ∀ c j, MeasurableSet (B c j)), (∀ c j, Bornology.IsBounded (B c j)) →
        ∀ (U : C → ℕ → Set ℂ) (hMembership : ∀ c j, MeasurableSet (U c j)),
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (d + 2) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((((d + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (d + 2) (z n))
        let v n c := z n + a n c / (s n : ℂ)
        let t n (native : Bool) c := if native then
          Real.sqrt (((((d + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (d + 2) (v n c)) else s n
        let μ n := matrixLaw (d + 2) (L n)
        ∀ {k : ℕ} (ordinaryOpen left : Fin k → Bool) (center : Fin k → C) (q : Fin k → ℕ)
          {b : ∀ n, Fin k → BandMatrix (d + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
          (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
          let hG n := (measurable_spectralGeometryWithRankMembership hMembership).comp
            (measurable_ringOpenBothScaleSeparatedSpectralGeometry (W := d + 2) (L := L n) (t n) (v n) hB)
          let hR n j := measurable_periodicRadialRankLineIndex (W := d + 2) (L := L n)
            (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hD n := (hG n).prodMk (measurable_fixedWidthRingOpenProjectorState ordinaryOpen left (hR n) (hb n))
          let hM n := (hG n).prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left (hR n) (hb n))
          let X := RingOpenBothScaleRankMembershipGeometry C
          let P := observationLaw (independentPlanarPoissonSampleLaw C)
            ((measurable_spectralGeometryWithRankMembership hMembership).comp
              (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB))
          (∀ j : Fin k, Tendsto (fun n ↦ (observationLaw (μ n) (hM n)).map (fun p ↦ (p.1, fun rs ↦ p.2 rs j)))
            atTop (𝓝 (sphericalProjectorWithGeometryLaw (d + 2) P))) ∧
          ∃ (v : ℕ → ℕ) (Q : ProbabilityMeasure (X × FixedWidthProjectorState (d + 2) k)),
            StrictMono v ∧ Q.map Prod.fst = P ∧
            (∀ᵐ x ∂(Q : Measure (X × FixedWidthProjectorState (d + 2) k)),
              x.2 ∈ fixedWidthUnitProjectorStates (d + 2) k) ∧
            Tendsto (fun n ↦ observationLaw (μ (v n)) (hD (v n))) atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (μ (v n)) (hM (v n))) atTop
              (𝓝 (fixedWidthEigenlineProjectorWithGeometryLaw Q)) ∧
            let Y := X × (Fin (d + 2) × Fin (d + 2) → Fin k → ℂ)
            let H n := observationLaw (μ (v n)) (hM (v n))
            let ν : Measure Y := fixedWidthEigenlineProjectorWithGeometryLaw Q
            ∀ {m p u : ℕ} (counts : Fin m → (Bool × Bool) × C × ℕ)
              (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
              (rs : Fin u → Fin (d + 2) × Fin (d + 2)) (i : Fin u → Fin k) (imag : Fin u → Bool),
              (∀ j, imag j = false ∨ (rs j).1 ≠ (rs j).2) →
              ∀ b : Fin u → ℝ,
                let c := ringOpenSpectralCountMembershipReadout counts memberships
                let label := eigenlineProjectorThresholdLabel c rs i imag b
                let hLabel := measurable_eigenlineProjectorThresholdLabel
                  (continuous_ringOpenSpectralCountMembershipReadout counts memberships).measurable rs i imag b
                TendstoUniformly (fun n E ↦ ((H n : Measure Y).map label).real E)
                  (fun E ↦ (ν.map label).real E) atTop ∧
                ∀ E : Set (((Fin m → ℕ) × (Fin p → Bool)) × (Fin u → Bool)), 0 < ν.real (label ⁻¹' E) →
                  (∀ᶠ n in atTop, 0 < (H n : Measure Y).real (label ⁻¹' E)) ∧
                  Tendsto (fun n ↦ conditionedObservationLaw (H n : Measure Y)
                    (measurable_id.prodMk hLabel) (label ⁻¹' E))
                    atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hLabel) (label ⁻¹' E)))

set_option maxHeartbeats 11500000 in
theorem bulkSeparatedRingOpenRankMembershipFixedWidthProjectorThresholdSubsequenceLaw_of_projectors
    (hProjectors : BulkSeparatedRingOpenRankMembershipFixedWidthEigenlineProjectorSubsequenceLaw.{u}) :
    BulkSeparatedRingOpenRankMembershipFixedWidthProjectorThresholdSubsequenceLaw.{u} := by
  intro δ hδ hδ' d L hL hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb U hMembership
    _ _ s v t μ k ordinaryOpen left center q b hb hbInv hG hR hD hM X P
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  obtain ⟨hSingle, subseq, Q, ht, hQ, hSupp, hState, hWeak⟩ :=
    hProjectors δ hδ hδ' (d + 1) L hL hN hScale C a R hR₀ hA hGrowth hSep z hz
      B hB hBb U hMembership ordinaryOpen left center q hb hbInv
  refine ⟨hSingle, subseq, Q, ht, hQ, hSupp, hState, hWeak, ?_⟩
  intro Y H ν m p u counts memberships rs i imag hPart threshold c label hLabel
  exact tendsto_fixedWidthEigenlineProjectorThresholdLabel_of_weak H Q hSupp hWeak
    (continuous_ringOpenSpectralCountMembershipReadout counts memberships) rs i imag hPart threshold

end NHBandPoisson
