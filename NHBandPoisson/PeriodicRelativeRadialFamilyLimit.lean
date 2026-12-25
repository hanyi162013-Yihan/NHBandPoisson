module

public import NHBandPoisson.PoissonRelativeRadialFamilyMarks

/-! Relative ring offsets from a chosen radial rank converge
jointly with the eigenvalues and the original reference location. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Fin.CommRing

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

instance {k : ℕ} (i₀ : Fin k) : BorelSpace (RelativeRadialFamilyMarks i₀) := by
  have : SecondCountableTopology (OtherRankLabels i₀ → UnitAddCircle) := inferInstance
  have : BorelSpace (ℝ × (OtherRankLabels i₀ → UnitAddCircle)) := inferInstance
  infer_instance

theorem ringCircleCoordinate_sub_eq {L : ℕ} [NeZero L] (a b : Fin L) :
    ringCircleCoordinate (a - b) = ((blockCoordinate a - blockCoordinate b : ℝ) : UnitAddCircle) := by
  rw [AddCircle.coe_sub, ← ringCircleCoordinate_eq, ← ringCircleCoordinate_eq]
  unfold ringCircleCoordinate
  rw [map_sub, map_sub]

theorem relativeRadialFamilyMarks_sampled_offset {W L k : ℕ} [NeZero L]
    (i₀ : Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site W L)))
    (p : BandMatrix W L × (Fin k → Fin L)) (i : OtherRankLabels i₀) :
    (relativeRadialFamilyMarks i₀ (periodicSampledRadialFamilyMarks left s z r p)).2.2 i =
      ringCircleCoordinate (((familyAnchorRelativeEquiv i₀) p.2).1.val i.val) := by
  change ((blockCoordinate (p.2 i.val) - blockCoordinate (p.2 i₀) : ℝ) : UnitAddCircle) =
    ringCircleCoordinate (p.2 i.val - p.2 i₀)
  exact (ringCircleCoordinate_sub_eq _ _).symm

def BulkPeriodicSampledRelativeRadialFamilyMarkLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ),
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ (left : Fin k → Bool) (i₀ : Fin k),
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ (periodicSampledRadialFamilyMarkLaw left (s n) (z n) (r n)).map
            (relativeRadialFamilyMarks i₀)) atTop
            (𝓝 ((poissonRadialFamilyMarkLaw q).map (relativeRadialFamilyMarks i₀)))

theorem bulkPeriodicSampledRelativeRadialFamilyMarkLaw_of_sampledLaw
    (hLaw : BulkPeriodicSampledRadialFamilyMarkLaw) : BulkPeriodicSampledRelativeRadialFamilyMarkLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz k q r hr left i₀
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hLaw δ hδ hδ' W L hW hL hN hScale z hz k q r hr left) (continuous_relativeRadialFamilyMarks i₀)

end NHBandPoisson
