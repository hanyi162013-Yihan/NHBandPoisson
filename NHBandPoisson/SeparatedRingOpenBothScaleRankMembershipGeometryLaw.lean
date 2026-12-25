module

public import NHBandPoisson.SeparatedRingOpenBothScaleSpectralGeometryLaw
public import NHBandPoisson.SeparatedRingOpenBothScaleRankMembershipCoupling

/-! Joint weak laws keep entire radial membership arrays for prescribed Borel sets. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Classical

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev RingOpenBothScaleRankMembershipGeometry (C : Type*) :=
  RingOpenBothScaleSeparatedSpectralGeometry C × (((Bool × Bool) × C × ℕ × ℕ) → Bool)

def ringOpenSpectralCountMembershipReadout {C : Type*} {m p : ℕ}
    (counts : Fin m → (Bool × Bool) × C × ℕ) (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
    (g : RingOpenBothScaleRankMembershipGeometry C) : (Fin m → ℕ) × (Fin p → Bool) :=
  (fun j ↦ (g.1 (counts j).1).2.2 (counts j).2.1 (counts j).2.2,
    fun j ↦ g.2 (memberships j))

theorem continuous_ringOpenSpectralCountMembershipReadout {C : Type*} {m p : ℕ}
    (counts : Fin m → (Bool × Bool) × C × ℕ) (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ) :
    Continuous (ringOpenSpectralCountMembershipReadout counts memberships) :=
  (continuous_pi fun j ↦ (continuous_apply (counts j).2.2).comp ((continuous_apply (counts j).2.1).comp
    ((continuous_snd.comp continuous_snd).comp ((continuous_apply (counts j).1).comp
      continuous_fst)))).prodMk
    (continuous_pi fun j ↦ (continuous_apply (memberships j)).comp continuous_snd)

def spectralGeometryWithRankMembership {C : Type*} (U : C → ℕ → Set ℂ)
    (x : RingOpenBothScaleSeparatedSpectralGeometry C) : RingOpenBothScaleRankMembershipGeometry C :=
  (x, fun tag ↦ decide ((x tag.1).2.1 tag.2.1 tag.2.2.1 ∈ U tag.2.1 tag.2.2.2))

theorem measurable_spectralGeometryWithRankMembership {C : Type*} {U : C → ℕ → Set ℂ}
    (hU : ∀ c j, MeasurableSet (U c j)) : Measurable (spectralGeometryWithRankMembership U) := by
  apply measurable_id.prodMk
  apply measurable_pi_iff.mpr
  intro tag
  let view := tag.1
  let c := tag.2.1
  let q := tag.2.2.1
  let j := tag.2.2.2
  apply measurable_to_bool
  have hP : Measurable (fun x : RingOpenBothScaleSeparatedSpectralGeometry C ↦ (x view).2.1 c q) :=
    (measurable_pi_apply q).comp ((measurable_pi_apply c).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_pi_apply view))))
  change MeasurableSet {x : RingOpenBothScaleSeparatedSpectralGeometry C |
    decide ((x view).2.1 c q ∈ U c j) = true}
  have hEq : {x : RingOpenBothScaleSeparatedSpectralGeometry C | decide ((x view).2.1 c q ∈ U c j) = true} =
      (fun x : RingOpenBothScaleSeparatedSpectralGeometry C ↦ (x view).2.1 c q) ⁻¹' U c j := by
    ext x
    simp
  rw [hEq]
  exact hP (hU c j)

set_option maxHeartbeats 8500000 in
theorem tendsto_ringOpenBothScaleRankMembershipGeometryLaw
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
    {U : C → ℕ → Set ℂ} (hU : ∀ c j, MeasurableSet (U c j)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let t n (native : Bool) c := if native then
      Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c)) else s n
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n)) ((measurable_spectralGeometryWithRankMembership hU).comp (measurable_ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) hB)))
      atTop (𝓝 (observationLaw (independentPlanarPoissonSampleLaw C) ((measurable_spectralGeometryWithRankMembership hU).comp (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB)))) := by
  intro s v t
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz B hB hBb U hU
  let A n := BandMatrix (W n) (L n)
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, A n)
  let π n (p : S) := p.2 n
  let τ (p : S) := p.1.1
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let F n (x : A n) := spectralGeometryWithRankMembership U (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B x)
  let G (x : C → PlanarPoissonSample.State) :=
    spectralGeometryWithRankMembership U (ringOpenBothScaleSeparatedPoissonSpectralGeometry B x)
  have hF n : Measurable (F n) := (measurable_spectralGeometryWithRankMembership hU).comp
    (measurable_ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) hB)
  have hG : Measurable G := (measurable_spectralGeometryWithRankMembership hU).comp
    (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB)
  have hComplete : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) := by
    filter_upwards [hAS] with p hp
    have hGeometry : Tendsto (fun n ↦ ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B (π n p))
        atTop (𝓝 (ringOpenBothScaleSeparatedPoissonSpectralGeometry B (τ p))) :=
      tendsto_pi_nhds.mpr fun view ↦ (hp view.1 view.2).1.prodMk_nhds (hp view.1 view.2).2.1
    have hMembership : Tendsto (fun n (tag : (Bool × Bool) × C × ℕ × ℕ) ↦
        decide (rankedUnfoldedBandSpectrum (t n tag.1.2 tag.2.1) (v n tag.2.1)
          (cutPairView (π n p) tag.1.1) tag.2.2.1 ∈ U tag.2.1 tag.2.2.2))
        atTop (𝓝 (fun (tag : (Bool × Bool) × C × ℕ × ℕ) ↦
          decide (PlanarPoissonSample.radialSpectralPoint (τ p tag.2.1) tag.2.2.1 ∈ U tag.2.1 tag.2.2.2))) := by
      apply tendsto_pi_nhds.mpr
      intro tag
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hp tag.1.1 tag.1.2).2.2 tag.2.1 tag.2.2.1 tag.2.2.2] with n hEq
      rw [propext hEq]
    exact hGeometry.prodMk_nhds hMembership
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hF n).comp (hπ n)) (hG.comp hτ) hComplete
  have hTarget' : observationLaw P (hG.comp hτ) = observationLaw (independentPlanarPoissonSampleLaw C) hG := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (G ∘ τ) = (independentPlanarPoissonSampleLaw C).map G
    rw [← Measure.map_map hG hτ, hTarget]
  rw [hTarget'] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (F n ∘ π n) = (matrixLaw (W n) (L n)).map (F n)
  rw [← Measure.map_map (hF n) (hπ n), hSource]

end NHBandPoisson
