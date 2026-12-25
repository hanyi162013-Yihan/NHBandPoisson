module

public import NHBandPoisson.TranslatedWindowFrontier

/-! Counts in translated windows have a joint Poisson approximation
uniformly within an admissible growing observation region. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

theorem scaledBandWindowCount_translatedWindow {W L : ℕ}
    {s : ℝ} (hs : s ≠ 0) (z a : ℂ) (B : Set ℂ) (A : BandMatrix W L) :
    scaledBandWindowCount s z (translatedWindow a B) A =
      scaledBandWindowCount s (z+a/(s:ℂ)) B A := by
  classical
  rw [translatedWindow_eq_preimage,scaledBandWindowCount_eq_sum,scaledBandWindowCount_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  let x := orderedEigenvalues A j
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  have he : (s:ℂ)*(x-z)-a = (s:ℂ)*(x-(z+a/(s:ℂ))) := by
    field_simp
    ring
  change ((fun w ↦ w-a) ⁻¹' B).indicator (1 : ℂ → ℕ) ((s:ℂ)*(x-z)) =
    B.indicator (1 : ℂ → ℕ) ((s:ℂ)*(x-(z+a/(s:ℂ))))
  rw [← he]
  by_cases h : (s:ℂ)*(x-z)-a ∈ B
  · have hp : (s:ℂ)*(x-z) ∈ (fun w : ℂ ↦ w-a) ⁻¹' B := h
    rw [indicator_of_mem hp,indicator_of_mem h]
    rfl
  · have hp : (s:ℂ)*(x-z) ∉ (fun w : ℂ ↦ w-a) ⁻¹' B := h
    rw [indicator_of_notMem hp,indicator_of_notMem h]

theorem planarPoissonWindowCountVectorLaw_translatedWindow {I : Type*} [Fintype I]
    (B : I → Set ℂ) (hB : ∀ i,MeasurableSet (B i)) (a : I → ℂ) :
    planarPoissonWindowCountVectorLaw (fun i ↦ translatedWindow (a i) (B i)) =
      planarPoissonWindowCountVectorLaw B := by
  unfold planarPoissonWindowCountVectorLaw
  simp_rw [volume_translatedWindow _ (hB _)]

universe u

/-- The windows are translated within a common unfolding. A shift `a n i`
corresponds to changing the original spectral center to `z + a n i / s`. -/
def BulkRegularTranslatedWindowCountVariation (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ) (K : ℝ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) K) →
        (∀ i,volume (frontier (B i))=0) →
        ∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),(∀ n,0<R n) →
          (∀ n i,K+‖a n i‖≤R n) →
          Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0) →
          ∀ ε>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ S : Set (I → ℕ),
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z
              (fun i ↦ translatedWindow (a n i) (B i))).real S-
              (PlanarPoissonSample.borelWindowCountVectorLaw
                (fun i ↦ translatedWindow (a n i) (B i))).real S|≤ε

theorem bulkRegularTranslatedWindowCountVariation_of_rate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)}
    (hRate : BulkGrowingWindowFamilyPoissonRate.{u} μ) :
    BulkRegularTranslatedWindowCountVariation.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale I _ B K hB hBK hNull a R hR hBounds hGrowth ε hε
  obtain ⟨H,_,b,hb,hRate⟩ := hRate δ hδ hδ' W L hW hL hN hScale
  let U (n : ℕ) (i : I) := translatedWindow (a n i) (B i)
  let r (n : ℕ) := (((W n*L n:ℕ):ℝ))⁻¹
  have hU n i : MeasurableSet (U n i) := measurableSet_translatedWindow _ (hB i)
  have hUR n i : U n i ⊆ closedBall (0:ℂ) (R n) :=
    translatedWindow_subset_closedBall (hBK i) (hBounds n i)
  have hBb i : Bornology.IsBounded (B i) := isBounded_closedBall.subset (hBK i)
  have hr n : 0<r n := inv_pos.mpr (by exact_mod_cast (show 0<W n*L n from by
    exact Nat.mul_pos (by have := hW n; omega) (by have := hL n; omega)))
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hFrontier := tendsto_volumeReal_windowFrontierUnion_translated B hBb hNull a hr hr₀
  have hErr : Tendsto (fun n ↦ H*(volume.real (windowFrontierUnion (r n) (U n))+
    poissonObservationErrorScale (W n) (W n*L n) (R n+1))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hFrontier.add hGrowth).const_mul H
  filter_upwards [hRate,(tendsto_order.mp hGrowth).2 b hb,(tendsto_order.mp hErr).2 ε hε]
    with n hn hSmall hErrN
  intro z hz S s
  exact (hn (R n) (hR n) hSmall.le z hz I (U n) (hU n) (hUR n) S).trans hErrN.le

end NHBandPoisson
