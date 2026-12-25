module

public import NHBandPoisson.BulkGeometricSwitchTimeCoupling

/-! Summing continuous tests over the geometric switch times gives
almost-sure convergence. The matching controls all unit Lipschitz tests. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

def bandSegmentTieTimes {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L) : Set ℝ :=
  nearestTieTimes (bandSegmentUnfoldedPoints s z A) ∩ Ioo 0 r

set_option maxHeartbeats 11000000 in
theorem exists_bandGeometricSwitchTimeTestsCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P,
        let T := segmentNearestTieTimes r p.1.1
        let U n v := bandSegmentTieTimes (s n) (z n) r (cutPairView (p.2 n) v)
        (∀ (v : Bool) (f : ℝ → ℝ), Continuous f →
          Tendsto (fun n ↦ ∑ᶠ t ∈ U n v, f t) atTop (𝓝 (∑ᶠ t ∈ T, f t))) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (v : Bool) (f : ℝ → ℝ), LipschitzWith 1 f →
          |(∑ᶠ t ∈ U n v, f t)-(∑ᶠ t ∈ T, f t)| < ε := by
  intro s
  obtain ⟨P,hTarget,hSource,hGeom⟩ :=
    exists_bandGeometricSwitchTimeCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hr
  refine ⟨P,hTarget,hSource,?_⟩
  filter_upwards [hGeom] with p ⟨E,hE,T,F,hT,hInj,hNear,hTie⟩
  let : Fintype E := hE.fintype
  let U n v := bandSegmentTieTimes (s n) (z n) r (cutPairView (p.2 n) v)
  let S := segmentNearestTieTimes r p.1.1
  have hPoisson (f : ℝ → ℝ) : (∑ᶠ t ∈ S, f t) = ∑ j : E, f (T j) := by
    change (∑ᶠ t ∈ segmentNearestTieTimes r p.1.1, f t) = _
    rw [hT,finsum_mem_range (f := f) hInj,finsum_eq_sum_of_fintype]
  have hMatrix : ∀ᶠ n in atTop, ∀ (v : Bool) (f : ℝ → ℝ),
      (∑ᶠ t ∈ U n v, f t) = ∑ j : E, f (F n v j) := by
    filter_upwards [hTie] with n hn v f
    change (∑ᶠ t ∈ nearestTieTimes (bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)) ∩ Ioo 0 r,
      f t) = _
    rw [(hn v).2,finsum_mem_range (f := f) (hn v).1,finsum_eq_sum_of_fintype]
  refine ⟨?_,?_⟩
  · intro v f hf
    have h : Tendsto (fun n ↦ ∑ j : E, f (F n v j)) atTop (𝓝 (∑ j : E, f (T j))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ (hf.tendsto (T j)).comp (tendsto_pi_nhds.mp (hNear v) j)
    rw [← hPoisson f] at h
    exact h.congr' (hMatrix.mono fun _ hn ↦ (hn v f).symm)
  · intro ε hε
    have hM (v : Bool) : Tendsto (fun n ↦ ∑ j : E, dist (F n v j) (T j)) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (f := fun j n ↦ dist (F n v j) (T j)) Finset.univ
        (fun j _ ↦ (tendsto_pi_nhds.mp (hNear v) j).dist tendsto_const_nhds)
      simpa only [dist_self,Finset.sum_const_zero] using h
    have hSmall : ∀ᶠ n in atTop, ∀ v, (∑ j : E, dist (F n v j) (T j)) < ε :=
      eventually_all.mpr fun v ↦ (hM v).eventually (gt_mem_nhds hε)
    filter_upwards [hSmall,hMatrix] with n hn hMn v f hf
    rw [hMn v f,hPoisson f,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : E, |f (F n v j)-f (T j)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j : E ↦ f (F n v j)-f (T j))
      _ ≤ ∑ j : E, dist (F n v j) (T j) := Finset.sum_le_sum fun j _ ↦ by
        simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hf.dist_le_mul (F n v j) (T j)
      _ < ε := hn v

end NHBandPoisson
