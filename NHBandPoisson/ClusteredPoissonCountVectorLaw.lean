module

public import NHBandPoisson.MovingClusteredPoissonGeometry
public import NHBandPoisson.AlmostContinuousDiscreteLabels

/-! Finite clustered count families have a product law between clusters.
Each cluster has independent Poisson counts on the disjoint regions with
the same membership across all its translated windows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open PlanarPoissonSample

universe u

theorem map_independentPlanarPoissonSampleLaw_clustered_counts
    {C : Type*} (E : Finset C) {I : E → Type*} [∀ c, Fintype (I c)]
    (U : (c : E) → I c → Set ℂ)
    (hU : ∀ c i, MeasurableSet (U c i)) (hUb : ∀ c i, Bornology.IsBounded (U c i)) :
    (independentPlanarPoissonSampleLaw C).map
      (fun x c i ↦ PlanarPoissonSample.borelWindowCount (U c i) (x c.val)) =
      Measure.pi (fun c ↦ (planarPoissonWindowCountVectorLaw (fun K : WindowMembershipPatterns (I c) ↦
        PlanarPoissonSample.windowMembershipRegion (U c) K.val)).map windowCountsOfMembershipCounts) := by
  let R := E.restrict (π := fun _ : C ↦ PlanarPoissonSample.State)
  let S (c : E) (x : PlanarPoissonSample.State) (i : I c) := PlanarPoissonSample.borelWindowCount (U c i) x
  have hR : Measurable R := measurable_pi_iff.mpr fun c ↦ measurable_pi_apply c.val
  have hS c : Measurable (S c) := PlanarPoissonSample.measurable_borelWindowCountVector (hU c)
  have hRead : Measurable (Pi.map S) :=
    measurable_pi_iff.mpr fun c ↦ (hS c).comp (measurable_pi_apply c)
  let : ∀ c : E, IsProbabilityMeasure (PlanarPoissonSample.law.map (S c)) := fun c ↦
    (Measure.isProbabilityMeasure_map_iff (hS c).aemeasurable).mpr inferInstance
  change (independentPlanarPoissonSampleLaw C).map (Pi.map S ∘ R) = _
  rw [← Measure.map_map hRead hR, show (independentPlanarPoissonSampleLaw C).map R =
    Measure.pi (fun _ : E ↦ PlanarPoissonSample.law) from Measure.infinitePi_map_restrict _ (I := E)]
  change (Measure.pi (fun _ : E ↦ PlanarPoissonSample.law)).map (fun x c ↦ S c (x c)) = _
  rw [Measure.pi_map_pi (f := S) (fun c ↦ (hS c).aemeasurable)]
  exact congrArg Measure.pi (funext fun c ↦
    PlanarPoissonSample.borelWindowCountVectorLaw_eq_membershipProduct (hU c) (hUb c))

def clusteredCountReadout {C J : Type*} (E : Finset C) {I : E → Type*}
    (read : (c : E) → I c → (Bool × Bool) × J × ℕ)
    (g : RingOpenClusteredSpectralGeometry C J) (c : E) (i : I c) : ℕ :=
  g.2 (((read c i).1, (c.val, (read c i).2.1)), (read c i).2.2)

theorem continuous_clusteredCountReadout {C J : Type*} (E : Finset C) {I : E → Type*}
    (read : (c : E) → I c → (Bool × Bool) × J × ℕ) :
    Continuous (clusteredCountReadout E read) :=
  continuous_pi fun c ↦ continuous_pi fun i ↦
    (continuous_apply (((read c i).1, (c.val, (read c i).2.1)), (read c i).2.2)).comp continuous_snd

theorem measurable_clusteredCountReadout {C J : Type*} (E : Finset C) {I : E → Type*}
    (read : (c : E) → I c → (Bool × Bool) × J × ℕ) :
    Measurable (clusteredCountReadout E read) := by
  apply measurable_pi_iff.mpr
  intro c
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply _).comp measurable_snd

theorem map_ringOpenClusteredPoissonSpectralGeometry_clusteredCountReadout
    {C J : Type*} (E : Finset C) {I : E → Type*} [∀ c, Fintype (I c)]
    (read : (c : E) → I c → (Bool × Bool) × J × ℕ)
    (d : C → J → ℂ) {B : C × J → ℕ → Set ℂ}
    (hB : ∀ j m, MeasurableSet (B j m)) (hBb : ∀ j m, Bornology.IsBounded (B j m)) :
    let U (c : E) (i : I c) := translatedWindow (d c.val (read c i).2.1) (B (c.val, (read c i).2.1) (read c i).2.2)
    ((independentPlanarPoissonSampleLaw C).map (ringOpenClusteredPoissonSpectralGeometry d B)).map
      (clusteredCountReadout E read) =
        Measure.pi (fun c ↦ (planarPoissonWindowCountVectorLaw (fun K : WindowMembershipPatterns (I c) ↦
          PlanarPoissonSample.windowMembershipRegion (U c) K.val)).map windowCountsOfMembershipCounts) := by
  intro U
  rw [Measure.map_map (measurable_clusteredCountReadout E read)
    (measurable_ringOpenClusteredPoissonSpectralGeometry d hB)]
  exact map_independentPlanarPoissonSampleLaw_clustered_counts E U
    (fun c i ↦ measurableSet_translatedWindow _ (hB _ _))
    (fun c i ↦ isBounded_translatedWindow _ (hBb _ _))

set_option maxHeartbeats 12000000 in
theorem tendsto_movingClusteredRingOpenCountLabels
    (hLaw : BulkMovingClusteredRingOpenSpectralGeometryLaw.{u})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} [Countable C] (a : ℕ → C → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {J : Type u} [Countable J] (d : C → J → ℂ) (e : ℕ → C → J → ℂ)
    (he : ∀ c j, Tendsto (fun n ↦ e n c j) atTop (𝓝 (d c j)))
    {B : C × J → ℕ → Set ℂ} (hB : ∀ j m, MeasurableSet (B j m))
    (hBb : ∀ j m, Bornology.IsBounded (B j m))
    (E : Finset C) {I : E → Type u} [∀ c, Fintype (I c)]
    (read : (c : E) → I c → (Bool × Bool) × J × ℕ) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
    let t n (native : Bool) (j : C × J) := if native then
      Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (w n j)) else s n
    let Y := RingOpenClusteredSpectralGeometry C J
    let P n := observationLaw (matrixLaw (W n) (L n)) (measurable_ringOpenClusteredSpectralGeometry (t n) (w n) hB)
    let Q := observationLaw (independentPlanarPoissonSampleLaw C) (measurable_ringOpenClusteredPoissonSpectralGeometry d hB)
    let T := clusteredCountReadout E read
    let hT := (measurable_clusteredCountReadout E read)
    TendstoUniformly (fun n A ↦ ((P n : Measure Y).map T).real A)
      (fun A ↦ ((Q : Measure Y).map T).real A) atTop ∧
    ∀ A : Set ((c : E) → I c → ℕ), 0 < (Q : Measure Y).real (T ⁻¹' A) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (T ⁻¹' A)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
        (measurable_id.prodMk hT) (T ⁻¹' A))
        atTop (𝓝 (conditionedObservationLaw (Q : Measure Y) (measurable_id.prodMk hT) (T ⁻¹' A))) := by
  intro s v w t Y P Q T hT
  letI : DiscreteTopology ((c : E) → I c → ℕ) := inferInstance
  exact tendsto_discreteLabelLaw_of_ae_continuous P Q
    (hLaw δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz J d e he B hB hBb)
    hT (ae_of_all _ fun _ ↦ (continuous_clusteredCountReadout E read).continuousAt)

end NHBandPoisson
