module

public import NHBandPoisson.SeparatedRingOpenBothScaleRankMembershipGeometryLaw
public import NHBandPoisson.AlmostContinuousDiscreteLabels

/-! Finite Borel membership and spectral count labels converge in total
variation along the full sequence, including bounded widths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def ringOpenRankLabelReadout {C : Type*} {m p : ℕ}
    (counts : Fin m → (Bool × Bool) × C × ℕ) (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
    (g : RingOpenBothScaleRankMembershipGeometry C) : (Fin m → ℕ) × (Fin p → Bool) :=
  (fun j ↦ (g.1 (counts j).1).2.2 (counts j).2.1 (counts j).2.2, fun j ↦ g.2 (memberships j))

theorem continuous_ringOpenRankLabelReadout {C : Type*} {m p : ℕ}
    (counts : Fin m → (Bool × Bool) × C × ℕ) (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ) :
    Continuous (ringOpenRankLabelReadout counts memberships) :=
  (continuous_pi fun j ↦ (continuous_apply (counts j).2.2).comp ((continuous_apply (counts j).2.1).comp
    ((continuous_snd.comp continuous_snd).comp ((continuous_apply (counts j).1).comp continuous_fst)))).prodMk
    (continuous_pi fun j ↦ (continuous_apply (memberships j)).comp continuous_snd)

set_option maxHeartbeats 11600000 in
theorem tendsto_ringOpenRankLabelLaw
    (hCoupling : BulkSeparatedRingOpenBothScaleRankMembershipCoupling.{u})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} [Countable C] (a : ℕ → C → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {B : C → ℕ → Set ℂ} (hB : ∀ c j, MeasurableSet (B c j)) (hBb : ∀ c j, Bornology.IsBounded (B c j))
    {U : C → ℕ → Set ℂ} (hU : ∀ c j, MeasurableSet (U c j))
    {m p : ℕ} (counts : Fin m → (Bool × Bool) × C × ℕ) (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let t n (native : Bool) c := if native then
      Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c)) else s n
    let Y := RingOpenBothScaleRankMembershipGeometry C
    let P n := observationLaw (matrixLaw (W n) (L n)) ((measurable_spectralGeometryWithRankMembership hU).comp
      (measurable_ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) hB))
    let Q := observationLaw (independentPlanarPoissonSampleLaw C) ((measurable_spectralGeometryWithRankMembership hU).comp
      (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB))
    let T := ringOpenRankLabelReadout counts memberships
    let hT := (continuous_ringOpenRankLabelReadout counts memberships).measurable
    TendstoUniformly (fun n E ↦ ((P n : Measure Y).map T).real E)
      (fun E ↦ ((Q : Measure Y).map T).real E) atTop ∧
    ∀ E : Set ((Fin m → ℕ) × (Fin p → Bool)), 0 < (Q : Measure Y).real (T ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (T ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
        (measurable_id.prodMk hT) (T ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw (Q : Measure Y) (measurable_id.prodMk hT) (T ⁻¹' E))) := by
  intro s v t Y P Q T hT
  have hWeak := tendsto_ringOpenBothScaleRankMembershipGeometryLaw hCoupling
    hδ hδ' W L hW hL hN hScale a R hR hA hGrowth hSep z hz hB hBb hU
  exact tendsto_discreteLabelLaw_of_ae_continuous P Q hWeak hT
    (ae_of_all _ fun _ ↦ (continuous_ringOpenRankLabelReadout counts memberships).continuousAt)

end NHBandPoisson
