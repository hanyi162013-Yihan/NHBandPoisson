module

public import NHBandPoisson.ClusteredRankedSpectralGeometry
public import NHBandPoisson.ObservationCouplingConditionedLabels

/-! Every finite family of rank coincidence labels converges in total
variation. Conditioning on any positive limiting label event preserves
weak convergence of the full clustered spectral geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Classical

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

structure ClusteredRankPair (C J : Type*) where
  view : Bool
  cluster : C
  first : J × ℕ
  second : J × ℕ

def clusteredRankCoincidenceLabels {C J I : Type*} (pairs : I → ClusteredRankPair C J)
    (x : Bool → C → J × ℕ → ℂ) (i : I) : Bool :=
  if x (pairs i).view (pairs i).cluster (pairs i).first =
    x (pairs i).view (pairs i).cluster (pairs i).second then true else false

theorem measurable_clusteredRankCoincidenceLabels {C J I Ω : Type*} [MeasurableSpace Ω]
    (pairs : I → ClusteredRankPair C J) (x : Ω → Bool → C → J × ℕ → ℂ)
    (hX : ∀ b c j, Measurable (fun ω ↦ x ω b c j)) :
    Measurable (fun ω ↦ clusteredRankCoincidenceLabels pairs (x ω)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact Measurable.ite (measurableSet_eq_fun (hX _ _ _) (hX _ _ _)) measurable_const measurable_const

def ringOpenClusteredAnchorRank {C J : Type*} {W L : ℕ}
    (s : ℝ) (w : C × J → ℂ) (e : C → J → ℂ) (A : BandMatrix W L) (view : Bool) (c : C) (j : J × ℕ) : ℂ :=
  rankedUnfoldedBandSpectrum s (w (c, j.1)) (cutPairView A view) j.2 + e c j.1

def clusteredPoissonAnchorRank {C J : Type*}
    (d : C → J → ℂ) (p : C → PlanarPoissonSample.State) (_ : Bool) (c : C) (j : J × ℕ) : ℂ :=
  PlanarPoissonSample.translatedRadialSpectralPoint (d c j.1) (p c) j.2 + d c j.1

theorem measurable_ringOpenClusteredRankCoincidenceLabels {C J I : Type*} {W L : ℕ}
    (s : ℝ) (w : C × J → ℂ) (e : C → J → ℂ) (pairs : I → ClusteredRankPair C J) :
    Measurable (fun A : BandMatrix W L ↦ clusteredRankCoincidenceLabels pairs (ringOpenClusteredAnchorRank s w e A)) :=
  measurable_clusteredRankCoincidenceLabels pairs _ (fun b c j ↦
    (((measurable_pi_apply j.2).comp (measurable_rankedUnfoldedBandSpectrum s (w (c, j.1)))).comp
      (measurable_cutPairView W L b)).add_const (e c j.1))

theorem measurable_clusteredPoissonRankCoincidenceLabels {C J I : Type*} (d : C → J → ℂ)
    (pairs : I → ClusteredRankPair C J) :
    Measurable (fun p ↦ clusteredRankCoincidenceLabels pairs (clusteredPoissonAnchorRank d p)) :=
  measurable_clusteredRankCoincidenceLabels pairs _ (fun _ c j ↦
    ((PlanarPoissonSample.measurable_translatedRadialSpectralPoint (d c j.1) j.2).comp
      (measurable_pi_apply c)).add_const (d c j.1))

set_option maxHeartbeats 17000000 in
theorem tendsto_movingClusteredRankCoincidenceLabels
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{u})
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
    {m : ℕ} (pairs : Fin m → ClusteredRankPair C J) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
    let t n (native : Bool) (j : C × J) := if native then
      Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (w n j)) else s n
    let μ n := matrixLaw (W n) (L n)
    let ν := independentPlanarPoissonSampleLaw C
    let F n := ringOpenClusteredRankedSpectralGeometry (W := W n) (L := L n) (t n) (w n) B
    let G := ringOpenClusteredPoissonRankedSpectralGeometry d B
    let U n A := clusteredRankCoincidenceLabels pairs (ringOpenClusteredAnchorRank (W := W n) (L := L n) (s n) (w n) (e n) A)
    let V p := clusteredRankCoincidenceLabels pairs (clusteredPoissonAnchorRank d p)
    let hF n := measurable_ringOpenClusteredRankedSpectralGeometry (W := W n) (L := L n) (t n) (w n) hB
    let hG := measurable_ringOpenClusteredPoissonRankedSpectralGeometry d hB
    let hU n := measurable_ringOpenClusteredRankCoincidenceLabels (W := W n) (L := L n) (s n) (w n) (e n) pairs
    let hV := measurable_clusteredPoissonRankCoincidenceLabels d pairs
    TendstoUniformly (fun n A ↦ ((μ n).map (U n)).real A) (fun A ↦ (ν.map V).real A) atTop ∧
    ∀ A : Set (Fin m → Bool), 0 < ν.real (V ⁻¹' A) →
      (∀ᶠ n in atTop, 0 < (μ n).real (U n ⁻¹' A)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (μ n) ((hF n).prodMk (hU n)) (U n ⁻¹' A))
        atTop (𝓝 (conditionedObservationLaw ν (hG.prodMk hV) (V ⁻¹' A))) := by
  intro s v w t μ ν F G U V hF hG hU hV
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
    C a R hR hA hGrowth hSep z hz J d e he B hB hBb (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : S) := p.2 n
  let τ (p : S) := p.1.1
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  have hJoint : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, U n (π n p) = V (τ p) := by
    filter_upwards [hAS] with p hp
    refine ⟨tendsto_ringOpenClusteredRankedSpectralGeometry (fun n ↦ π n p) t w B d (τ p)
      (fun view native ↦ ⟨(hp view native).1, (hp view native).2.1, (hp view native).2.2.1⟩), ?_⟩
    simp only [funext_iff]
    apply eventually_all.mpr
    intro i
    let r := pairs i
    have hEq := (hp r.view false).2.2.2.2 r.cluster r.first.1 r.second.1 r.first.2 r.second.2
    filter_upwards [hEq] with n hn
    change (if ringOpenClusteredAnchorRank (s n) (w n) (e n) (π n p) r.view r.cluster r.first =
      ringOpenClusteredAnchorRank (s n) (w n) (e n) (π n p) r.view r.cluster r.second then true else false) =
      (if clusteredPoissonAnchorRank d (τ p) r.view r.cluster r.first =
        clusteredPoissonAnchorRank d (τ p) r.view r.cluster r.second then true else false)
    have hCond :
        ringOpenClusteredAnchorRank (s n) (w n) (e n) (π n p) r.view r.cluster r.first =
          ringOpenClusteredAnchorRank (s n) (w n) (e n) (π n p) r.view r.cluster r.second ↔
        clusteredPoissonAnchorRank d (τ p) r.view r.cluster r.first =
          clusteredPoissonAnchorRank d (τ p) r.view r.cluster r.second := hn
    simp [hCond]
  exact ⟨tendstoUniformly_labelLaw_of_ae_eventually_eq P μ ν hπ hτ hU hV (hJoint.mono fun _ h ↦ h.2),
    tendsto_conditionedObservation_with_discreteLabel_of_coupling P μ ν hπ hτ hF hG hU hV hJoint⟩

end NHBandPoisson
